-- Prove2me | Theorems.hex_c7.hex_8c.Thm_LatticeLindbladSim_lemma_3_3
-- name    : LatticeLindbladSim.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:15.113555+00:00
-- url     : https://prove2.me/theorems/c78c83d8-6551-5183-b36c-3840dd276710
-- title:
--   Lemma 3.3 — a_{α,e}(τ) acts on S_K as an ℓ¹-combination of S_K elements of weight ≤ K (both a(τ)ϕ and ϕa†(τ))
-- statement:
--   Let $\mathcal L$ obey Eqs. (1)–(2), $K\ge1$ and $\phi\in S_K$ (Definition 3.2: $\phi=\Omega_1\mathcal U_{A_1}(t_1,s_1)\cdots\Omega_M\mathcal U_{A_M}(t_M,s_M)(\sigma_S\otimes|vac\rangle\langle vac|)$ with $\|\Omega_i\|_\diamond\le1$, $\|\sigma_S\|_1\le1$ and at most $K$ of the intervals $(t_i,s_i)_{ord}$ containing any point). For every field $(\alpha,e)$ the left product $a_{\alpha,e}(\tau)\phi$ — defined for almost every $\tau$ through the smeared annihilators on exponential vectors — has a representative such that for **every** $\tau$, $a_{\alpha,e}(\tau)\phi=\sum_ic_i\phi_i$ (finite sum) with $\phi_i\in S_K$ and $\sum_i|c_i|\le K$. The same holds for $\phi\,a^\dagger_{\alpha,e}(\tau)=(a_{\alpha,e}(\tau)\phi^\dagger)^\dagger$.
--
--   Differences from the source:
--   - reading: a_{α,e}(τ)ϕ for any τ (pointwise field, symmetric-δ convention at endpoints) → a representative Aϕ of the almost-everywhere defined left multiplication (IsLeftAnnPt: Aϕ(τ)χ is the pointwise annihilation of ϕχ, characterized by ∫conj(f)⟨w⊗e(k), Aϕ(τ)χ⟩ = ⟨w⊗e(k), a(f)ϕχ⟩); the expansion is required at every τ for that representative; ϕa†(τ) := (a(τ)ϕ†)†; reason: a(τ)ϕ is only defined almost everywhere; the paper's endpoint values (Θ = ±1/2) are one choice of representative and the lemma holds for it
--   - encoding: vectorized operators |ϕ⟫ and super-operators on them → bounded operators on ℓ²(S; F) and maps between them (adOp, superExt, vacState); Ω_i linear system super-operators with RandomDimReduction.Channel.diamond (Ω_i) ≤ 1, σ_S with QAlgorithms.traceNorm σ_S ≤ 1; reason: vectorization is a notation for the same operators
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.3, p. 7

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

namespace LatticeLindbladSim

/-- **Lemma 3.3** (arXiv:2609.36203v1, p. 7), boundedness of `a_{α,e}(τ)` in `S_K`.
Let `K ≥ 1` and `ϕ ∈ S_K` (Definition 3.2). For every field `j = (e, α)` the operator
`a_j(τ) ϕ` (left multiplication by the pointwise annihilator, defined for almost every `τ`;
`Aϕ` is a representative) satisfies, for every `τ`, `a_j(τ)ϕ = ∑_i c_i ϕ_i` (a finite sum) with
`ϕ_i ∈ S_K` and `∑_i |c_i| ≤ K`; the same holds for `ϕ a†_j(τ)`. -/
theorem lemma_3_3 (d n : ℕ) (D : LindbladData n d) (hD : D.Admissible)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : TestFn (Field n d) → F) (he : IsFockRealization e)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (hU : IsHPFamily D e U)
    (K : ℕ) (hK : 1 ≤ K) (ϕ : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F)
    (hϕ : InSK e U K ϕ) (j : Field n d) :
    (∃ Aϕ : ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
      IsLeftAnnPt e j ϕ Aϕ ∧
      ∀ τ : ℝ, ∃ (r : ℕ) (c : Fin r → ℂ) (ψ : Fin r → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F)),
        (∀ i, InSK e U K (ψ i)) ∧ ∑ i, ‖c i‖ ≤ K ∧ Aϕ τ = ∑ i, c i • ψ i) ∧
    (∃ Bϕ : ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
      IsRightCreaPt e j ϕ Bϕ ∧
      ∀ τ : ℝ, ∃ (r : ℕ) (c : Fin r → ℂ) (ψ : Fin r → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F)),
        (∀ i, InSK e U K (ψ i)) ∧ ∑ i, ‖c i‖ ≤ K ∧ Bϕ τ = ∑ i, c i • ψ i) := by sorry

end LatticeLindbladSim
