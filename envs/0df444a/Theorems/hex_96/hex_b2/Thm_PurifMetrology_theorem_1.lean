-- Prove2me | Theorems.hex_96.hex_b2.Thm_PurifMetrology_theorem_1
-- name    : PurifMetrology.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:52.991593+00:00
-- url     : https://prove2.me/theorems/96b2fd9d-1e8c-5c43-bcde-695d746034ae
-- title:
--   Theorem 1 — the QCRB and HCRB of $\rho_\theta$ equal those of its purification with environmental nuisance parameters
-- statement:
--   Assume the regularity conditions (1)–(6) of Appendix A: Θ ⊆ ℝ^m open and bounded; ρ_θ a family of d×d density matrices of rank r with a C³ eigen-decomposition ρ_θ = Σ_{i≤r} λ_i,θ |e_i,θ⟩⟨e_i,θ| (positive eigenvalues distinct, kernel vectors completing an orthonormal basis); ρ injective on Θ; J(ρ_θ) ≻ 0 on Θ. Let Ω ⊆ ℝ^{r²−1} be open and bounded and, for φ ∈ Ω, let {|f_j,φ⟩}_{j≤r} be an orthonormal basis of H_E = ℂ^r with ∂/∂φ_i |f_j,φ⟩ = −i H_i,φ |f_j,φ⟩, where {H_i,φ}_{i=1}^{r²−1} is a basis of the traceless Hermitian operators on H_E. Let ψ_θ,φ = |ψ_θ,φ⟩⟨ψ_θ,φ| with |ψ_θ,φ⟩ = Σ_{j≤r} √λ_j,θ |e_j,θ⟩_S |f_j,φ⟩_E (Eq. (6)), a pure-state model with the m + r² − 1 parameters ϕ = (θ, φ), θ first. Then for every (θ, φ) ∈ Θ × Ω:
--
--   (7) J(ρ_θ)⁻¹ = (J(ψ_θ,φ)⁻¹)_SS, the θ–θ block of the inverse of the QFIM of the purification;
--
--   (8) for every real cost matrix W ≻ 0, C_H(ρ_θ, W) = C_H(ψ_θ,φ, W*), where W* = diag(W, 0) is W in the θ–θ block and zero elsewhere, and C_H(ψ_θ,φ, W*) is Eq. (5) for the pure model with m + r² − 1 parameters (Hermitian X_i on ℂ^{dr}).
--
--   Differences from the source:
--   - reading: "for some fixed (θ, φ) ∈ Θ × Ω" → ∀ θ ∈ Θ, ∀ φ ∈ Ω; reason: the proof works at an arbitrary fixed point and the result is applied at every point (Theorem 2, Appendix C)
--   - reading: C_H(ρ, W) := min_X … (Eq. (5)) → hcrb := sInf of the objective values over the X satisfying Eq. (4); reason: attainment is not part of the statement; the value set is bounded below by 0 for W ⪰ 0 and nonempty under (6) (and, for ψ, by Appendix B), so the infimum is the paper's min whenever it is attained
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
--   - encoding: ∂/∂φi |fj,φ⟩ = −iHi,φ |fj,φ⟩ for φ ∈ Ω → IsEnvBasis.deriv_eq: at every φ ∈ Ω each entry of f j has the partial derivative (HasLineDerivAt in the coordinate direction e_i) −I • (H i φ *ᵥ f j φ); all partial derivatives ∂_i (in qfim, hcrb) are lineDeriv along e_i; reason: this is the page's hypothesis that the partial derivatives exist with these values; no differentiability in other directions is assumed
--   - encoding: QFIM J (SLD), Eq. (F2) for ρθ and (C19) for pure states → qfim: Eq. (F2) over Mathlib's eigenbasis of ρ x, sum over λ_k + λ_{k′} > 0, for every density-matrix family; the pure family is ϕ ↦ |ψ_ϕ⟩⟨ψ_ϕ|, where (F2) equals (C19); reason: (F2) is basis independent and is the paper's formula; one definition covers the mixed and the pure families
--   - encoding: J(ψθ,φ), W* ∈ ℝ^{(m+r²−1)×(m+r²−1)}, first m indices θ, the rest φ; (·)_SS the θ–θ block → parameter index type Fin m ⊕ Fin (r²−1) (inl = θ, inr = φ) in EuclideanSpace ℝ (Fin m ⊕ Fin (r²−1)); (·)_SS = submatrix Sum.inl Sum.inl; W* = fromBlocks W 0 0 0; reason: the same ordering written as a sum type; the Euclidean norm of ℝ^{m+r²−1} is unchanged
-- source:
--   arXiv:2605.03975v3, Theorem 1, p. 3

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_b5.hex_4a.Def_PurifMetrology_purification

namespace PurifMetrology

open Matrix

/-- **Theorem 1** (arXiv:2605.03975v3, p. 3).  Under the regularity conditions (1)–(6) of
Appendix A, let `|ψ_{θ,φ}⟩ = Σ_{j ≤ r} √λ_{j,θ} |e_{j,θ}⟩|f_{j,φ}⟩` be the purification of Eq. (6)
with nuisance parameters `φ ∈ Ω` (`Ω` open and bounded), `∂_{φ_i}|f_{j,φ}⟩ = −i H_{i,φ}|f_{j,φ}⟩`
and `{H_{i,φ}}` a basis of the traceless Hermitian operators on `H_E`.  Then for every
`(θ, φ) ∈ Θ × Ω`:
(7) `J(ρ_θ)⁻¹ = (J(ψ_{θ,φ})⁻¹)_{SS}` (the θ–θ block of the inverse QFIM of the purification), and
(8) for every cost matrix `W ≻ 0`, `C_H(ρ_θ, W) = C_H(ψ_{θ,φ}, W*)` with `W* = diag(W, 0)`. -/
theorem theorem_1 {m d r : ℕ} (hrd : r ≤ d)
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA Θ ρ r lam e)
    (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (hE : IsEnvBasis Ω f H) :
    (∀ θ ∈ Θ, ∀ φ ∈ Ω,
      (qfim ρ θ)⁻¹ =
        ((qfim (purFamily hrd lam e f) (joinParam θ φ))⁻¹).submatrix Sum.inl Sum.inl) ∧
    (∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosDef → ∀ θ ∈ Θ, ∀ φ ∈ Ω,
      hcrb ρ θ W = hcrb (purFamily hrd lam e f) (joinParam θ φ) (weightStar W)) := by sorry

end PurifMetrology
