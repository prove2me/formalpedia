-- Prove2me | Theorems.hex_ce.hex_31.Thm_UniformKIV_bootstrap_cov_estimation
-- name    : UniformKIV.bootstrap_cov_estimation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:49.793596+00:00
-- url     : https://prove2.me/theorems/ce31475e-7605-59bb-b30e-2b0a093f3fc0
-- title:
--   Covariance estimation for the anti-symmetric bootstrap (Lemma B.6, projected form)
-- statement:
--   Let $H$ be a separable real Hilbert space and let $U_1,\dots,U_n$ ($n\ge1$) be i.i.d. with a centred law $\rho$ on $H$ that is $a$-bounded: $\|U\|\le a$ almost surely. Let
--
--   $$\Sigma=E(U\otimes U^*),\qquad \sigma(0)=\Big(\sum_{s\ge1}\nu_s(\Sigma)\Big)^{1/2}=(\operatorname{tr}\Sigma)^{1/2}.$$
--
--   Fix an orthonormal family $v_1,\dots,v_k$ in $H$ with projection $\Pi$, and $\eta\in(0,1]$; write $L=\log(2/\eta)$ and $\bar U=\frac1n\sum_l U_l$.
--
--   1. (Projected covariance error.) Let $\hat S_{ij}=\frac1n\sum_l\langle v_i,U_l\rangle\langle v_j,U_l\rangle-\langle v_i,\bar U\rangle\langle v_j,\bar U\rangle$ and $S_{ij}=\langle v_i,\Sigma v_j\rangle$. With probability at least $1-2\eta$,
--   $$\|\hat S-S\|_{HS}\le 3a\,\sigma(0)\sqrt{\frac{L}{n}}+\frac{26a^2L}{n}+\frac{32a^2L^2}{n^2}.$$
--   2. (Tail trace.) Let $t=E\|U-\Pi U\|^2=\operatorname{tr}(\Pi^\perp\Sigma\Pi^\perp)$. With probability at least $1-\eta$,
--   $$\frac1n\sum_{l=1}^n\|U_l-\Pi U_l\|^2\le t+3a\sqrt{\frac{tL}{n}}+\frac{4a^2L}{n}.$$
--
--   These are the two covariance estimates that feed the abstract bound of the bootstrap coupling: the first controls the projected discrepancy between the centred empirical covariance $\hat\Sigma=E_n(U\otimes U^*)-\bar U\otimes\bar U^*$ and $\Sigma$, the second the trace of $\hat\Sigma$ outside the projection. Both follow from Bernstein's inequality for bounded random elements of a Hilbert space.
--
--   **Formalization Note.** The source bounds $\|\hat\Sigma-\Sigma\|_{HS}$ and $\operatorname{tr}\{\Pi^\perp(\hat\Sigma-\Sigma)\Pi^\perp\}\vee0$ with constants in maximum form; here the first bound is stated for the compressions to the span of the $v_a$ (written in their coordinates, which is at most the full Hilbert–Schmidt error), the second for $\frac1n\sum_l\|\Pi^\perp U_l\|^2\ge\operatorname{tr}(\Pi^\perp\hat\Sigma\Pi^\perp)$, and the constants are those produced by the Hilbert-space Bernstein inequality in the form $3\sigma\sqrt{L}+4bL/\sqrt n$.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v4, https://arxiv.org/abs/2302.06578, Appendix B, Lemma B.6 (Covariance estimation, p. 47), proved in Appendix L as Lemma L.1 (p. 83) and Lemma L.2 (pp. 83–84).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.bootstrap_cov_estimation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hmean : ∫ x, x ∂ρ = 0) (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ) {u | 3 * a * localWidth (∫ x, outer x x ∂ρ) 0 *
          Real.sqrt (Real.log (2 / η) / n) + 26 * a ^ 2 * Real.log (2 / η) / n +
          32 * a ^ 2 * Real.log (2 / η) ^ 2 / (n : ℝ) ^ 2 <
        Real.sqrt (∑ i, ∑ j, ((n : ℝ)⁻¹ * ∑ l, ⟪v i, u l⟫_ℝ * ⟪v j, u l⟫_ℝ -
          ⟪v i, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ * ⟪v j, (n : ℝ)⁻¹ • ∑ l, u l⟫_ℝ -
          ⟪v i, (∫ x, outer x x ∂ρ) (v j)⟫_ℝ) ^ 2)}).toReal ≤ 2 * η ∧
    (Measure.pi (fun _ : Fin n => ρ) {u |
        (∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) +
          3 * a * Real.sqrt ((∫ x, ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ^ 2 ∂ρ) * Real.log (2 / η) / n) +
          4 * a ^ 2 * Real.log (2 / η) / n <
        (n : ℝ)⁻¹ * ∑ l, ‖u l - ∑ j, ⟪v j, u l⟫_ℝ • v j‖ ^ 2}).toReal ≤ η := by sorry
