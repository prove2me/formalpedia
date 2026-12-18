-- Prove2me | Theorems.hex_83.hex_4d.Thm_UniformKIV_relative_bias_under_table_two
-- name    : UniformKIV.relative_bias_under_table_two
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:11.88648+00:00
-- url     : https://prove2.me/theorems/834d984b-5757-55bf-8fff-4917f336b27d
-- title:
--   Polynomial bias decay relative to the variance scale
-- statement:
--   Suppose the assumptions of Proposition 1 hold along a sequence $\lambda_n=\mu_n^\iota$ with $0<\iota\le1$, $0<\mu_n\le\lambda_n\le1$, and the strict regularization condition eventually. Let $\rho>1$. If $n^{1+\varepsilon}\le K\lambda_n^{-(\rho+2\alpha)}$ eventually with $K,\varepsilon>0$, then for a fixed $C>0$ and all sufficiently large $n$,
--   $$\frac{\sqrt n\,\|h_{\mu_n,\lambda_n}-h_0\|}{\lambda_n^{-\rho/2}}\le Cn^{-\varepsilon/2}.$$
--
--   This controls the deterministic centering error when passing from inference about the regularized target to inference about the structural function.
-- source:
--   Lob, Singh and Vijaykumar, https://arxiv.org/pdf/2511.21603v3, Appendix I.2.1, p. 99, bias comparison and first row of Table 2.

import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
open UniformKIV Filter

theorem UniformKIV.relative_bias_under_table_two {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρ ι : ℝ) (hρ : 1 < ρ) (hi : 0 < ι) (hi' : ι ≤ 1)
    (μ lam : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) (hμl : ∀ n, μ n ≤ lam n)
    (hl1 : ∀ n, lam n ≤ 1) (hreg : ∀ n, lam n = μ n ^ ι)
    (hstrict : ∀ᶠ n : ℕ in atTop, μ n ^ β * r < lam n ^ ((1:ℝ)/2))
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K)
    (hwin : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) ≤ K*lam n^(-(ρ+2*α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * ‖hml M (μ n) (lam n) - M.h0‖ / lam n ^ (-ρ/2) ≤ C * (n:ℝ)^(-ε/2) := by sorry
