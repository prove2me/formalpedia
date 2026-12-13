-- Prove2me | Theorems.hex_ce.hex_6f.Thm_OpCharQT_lemma_22
-- name    : OpCharQT.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:22.821019+00:00
-- url     : https://prove2.me/theorems/ce6f27f9-8a8d-51a0-97a9-d5301c117881
-- title:
--   Lemma 22: an orthogonal $C=\int C_\lambda\,dm$ is pure iff $\int C_\lambda C_\lambda^T\,dm=\mathbb 1$ (corrected: almost every $\lambda$)
-- statement:
--   Let $m$ be a probability measure on a measurable space $\Lambda$, and let $\lambda\mapsto C_\lambda\in\mathbb R^{n\times n}$ be square integrable (entrywise). Suppose the matrix $C=\int C_\lambda\,dm(\lambda)$ is orthogonal, $CC^T=\mathbb 1$. Then
--   $$C_\lambda=C\ \text{ for $m$-almost every }\lambda\quad\Longleftrightarrow\quad\int C_\lambda C_\lambda^T\,dm(\lambda)=\mathbb 1.$$
--
--   The lemma turns the orthogonality test of Sec. V into the statement that every component of a de Finetti decomposition reproduces the target correlations.
--
--   Differences from the source:
--   - correction: "∀λ, C = C_λ" → C_λ = C for m-almost every λ; reason: false as printed for measures with null sets: Λ = {0, 1}, m = δ₀, C₀ = C = 1, C₁ = 0 satisfies ∫C_λ dm = C and ∫C_λC_λᵀ dm = 1 but C₁ ≠ C; the proof's step from a vanishing integral of a positive semidefinite integrand only gives m-almost everywhere; nothing is excluded when every point has positive mass
--   - reading: "convex decomposition C = ∫ dm(λ) C_λ" → m a probability measure; reason: a convex decomposition is an average
--   - encoding: integrals of matrix-valued functions; ∫C_λC_λᵀ dm assumed to exist → entrywise integrals; entrywise square integrability; reason: square integrability is exactly what makes ∫C_λC_λᵀ dm defined; it only excludes undefined cases
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 22, p. 13

import Mathlib

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 22 (arXiv:2610.03694v2, p. 13), corrected to "almost every `λ`". Let `m` be a
probability measure, `λ ↦ C_λ ∈ ℝ^{n×n}` square integrable (entrywise), and
`C = ∫ C_λ dm(λ)` (entrywise) orthogonal (`C Cᵀ = 1`). Then `C_λ = C` for `m`-almost every `λ`
iff `∫ C_λ C_λᵀ dm(λ) = 1`. -/
theorem lemma_22 {Λ : Type*} [MeasurableSpace Λ] (m : MeasureTheory.Measure Λ)
    [MeasureTheory.IsProbabilityMeasure m] (n : ℕ) (Cfam : Λ → Matrix (Fin n) (Fin n) ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun x => Cfam x i j) 2 m)
    (Cm : Matrix (Fin n) (Fin n) ℝ) (hC : ∀ i j, Cm i j = ∫ x, Cfam x i j ∂m)
    (horth : Cm * Cm.transpose = 1) :
    (∀ᵐ x ∂m, Cfam x = Cm) ↔ ∀ i j, ∫ x, (Cfam x * (Cfam x).transpose) i j ∂m = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by sorry

end OpCharQT
