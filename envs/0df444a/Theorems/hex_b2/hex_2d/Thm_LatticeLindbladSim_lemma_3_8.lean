-- Prove2me | Theorems.hex_b2.hex_2d.Thm_LatticeLindbladSim_lemma_3_8
-- name    : LatticeLindbladSim.lemma_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:50.359676+00:00
-- url     : https://prove2.me/theorems/b22de1ed-926c-50af-a356-d4fa97cf39f2
-- title:
--   Lemma 3.8 — three-layer HHKL decomposition of the dilated evolution: diamond error ≤ ε for every l ≥ a(t−s) + b log(N/ε) + c
-- statement:
--   Fix $d$. There are constants $a,b,c>0$ (depending only on $d$) such that for every $N\ge1$, every Lindbladian obeying Eqs. (1)–(2), all $0\le s\le t$, $0<\varepsilon<1$ and every integer $l>0$ with $l\ge a(t-s)+b\log(N/\varepsilon)+c$, the channel $\mathcal E^{(l)}(t,s)=\mathrm{tr}_E[U^{(l)}(t,s)((\cdot)\otimes|vac\rangle\langle vac|)U^{(l)}(t,s)^\dagger]$ of the three-layer unitary $U^{(l)}=U^{(l)}_3(t,s)U^{(l)}_2(s,t)U^{(l)}_1(t,s)$ of Eqs. (28)–(29) satisfies $\|\mathcal E^{(l)}(t,s)-e^{\mathcal L(t-s)}\|_\diamond\le\varepsilon$.
--
--   Differences from the source:
--   - reading: 'if l is chosen as l = Θ(|t−s|) + Θ(log(N/ε))' → ∃ a b c > 0 (depending only on d, chosen before N, s, t, ε, l and the Lindbladian) such that every integer l ≥ a(t−s) + b log(N/ε) + c works; reason: the proof bounds the error by c₀N exp(v₀|t−s| − l/ξ₀) for every l; a statement for one particular l would be weaker
--   - encoding: products ∏_j of the commuting block unitaries in each layer (Eq. (29)) → List products with j = 0 leftmost; blocks are site intervals intersected with [1:N] (edgesIn); reason: factors of one layer act on disjoint edge sets and commute
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
--   - encoding: exp(L t) → superExp t 𝓛: the matrix exponential of t·(matrix of 𝓛 in the matrix-unit basis), read back as a superoperator; reason: the superoperator exponential of a linear map on a finite-dimensional space is basis independent
-- source:
--   arXiv:2609.36203v1, Lemma 3.8, p. 10

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Lemma 3.8** (arXiv:2609.36203v1, p. 10). Fix `d`. There are constants `a, b, c > 0` such that
for every chain of `N = n + 1` sites, every Lindbladian obeying Eqs. (1)–(2), all times
`0 ≤ s ≤ t`, every `0 < ε < 1` and every integer `l > 0` with `l ≥ a(t − s) + b log(N/ε) + c`, the
channel `E^(l)(t,s) = tr_E[U^(l)(t,s)((·) ⊗ |vac⟩⟨vac|)U^(l)(t,s)†]` of the three-layer unitary
(Eqs. (28)–(29)) satisfies `‖E^(l)(t,s) − exp(𝓛(t − s))‖_◇ ≤ ε`. -/
theorem lemma_3_8 (d : ℕ) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      ∀ (n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (s t ε : ℝ) (l : ℕ), 0 ≤ s → s ≤ t → 0 < ε → ε < 1 → 0 < l →
        a * (t - s) + b * Real.log (((n : ℝ) + 1) / ε) + c ≤ (l : ℝ) →
        RandomDimReduction.Channel.diamond
            (fun X => hhklChannel e U l t s X - lindbladExp D (t - s) X) ≤ ENNReal.ofReal ε := by sorry

end LatticeLindbladSim
