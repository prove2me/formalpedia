-- Prove2me | Theorems.hex_ac.hex_01.Thm_LatticeLindbladSim_lemma_C_1
-- name    : LatticeLindbladSim.lemma_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:56.923037+00:00
-- url     : https://prove2.me/theorems/ac01f403-22bb-53b0-b3ff-ac720bc4862c
-- title:
--   Lemma C.1 — even/odd Trotter splitting of an M-stage dilated evolution: ‖E − E^split‖_◇ ≤ C M³ N t_max δ
-- statement:
--   Fix $d$. There is a constant $C>0$, independent of $M$, $N$, the times, $\delta$ and the Lindbladian, such that for every Lindbladian obeying Eqs. (1)–(2) on $N$ sites, every $\delta>0$ and every $M$-stage unitary $U=U_{A_M}(t_M,s_M)\cdots U_{A_1}(t_1,s_1)$ ($M\ge1$, $t_i=n_i\delta$, $s_i=m_i\delta$, Eq. (41)), the vacuum-traced channel $\mathcal E$ (Eq. (42)) and the channel $\mathcal E^{split}$ of the even/odd split of every $\delta$-step (Eqs. (151)–(155)) satisfy $\|\mathcal E-\mathcal E^{split}\|_\diamond\le CM^3Nt_{max}\delta$, $t_{max}=\max_{i,j}|t_i-s_j|$.
--
--   Differences from the source:
--   - reading: the undefined t in CM³Ntδ → t_max = max_{i,j} |t_i − s_j| (Stages.tmax); reason: the proof sums the second-order terms over the δ-bins of each stage, at most t_max/δ per stage; Lemma 3.9 uses the same quantity
--   - reading: C independent of M, N, t, δ → C chosen after d and before everything else; reason: the lemma does not claim independence of d
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma C.1, p. 36

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Lemma C.1** (arXiv:2609.36203v1, p. 36), Trotter decomposition error. Fix `d`. There is a
constant `C > 0`, independent of `M`, `N`, `t`, `δ` and of the Lindbladian, such that for every
`M`-stage unitary `U = U_{A_M}(t_M, s_M) ⋯ U_{A_1}(t_1, s_1)` with `t_i = n_i δ`, `s_i = m_i δ` (Eq. (41))
the vacuum-traced channel `E` (Eq. (42)) and its even/odd Trotter split `E^split` (Eqs. (151)–(155))
satisfy `‖E − E^split‖_◇ ≤ C M³ N t_max δ`, `t_max = max_{i,j} |t_i − s_j|`. -/
theorem lemma_C_1 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (St : Stages n) (δ : ℝ), 1 ≤ St.M → 0 < δ →
        RandomDimReduction.Channel.diamond
            (fun X => stagesChannel e U St δ X - splitChannel e U St δ X) ≤
          ENNReal.ofReal (C * (St.M : ℝ) ^ 3 * ((n : ℝ) + 1) * St.tmax δ * δ) := by sorry

end LatticeLindbladSim
