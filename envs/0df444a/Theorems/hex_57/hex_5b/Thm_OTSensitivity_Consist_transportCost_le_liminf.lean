-- Prove2me | Theorems.hex_57.hex_5b.Thm_OTSensitivity_Consist_transportCost_le_liminf
-- name    : OTSensitivity.Consist.transportCost_le_liminf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:23.710514+00:00
-- url     : https://prove2.me/theorems/575bb34e-0c4d-5742-949d-3831ca62a553
-- title:
--   Lower semicontinuity of the optimal transport cost under weak convergence of both marginals
-- statement:
--   Let $\mathsf Y$ be a Polish space with its Borel $\sigma$-algebra and let $k:\mathsf Y\times\mathsf Y\to[0,+\infty]$ be continuous. For probability measures $\alpha,\beta$ on $\mathsf Y$ write
--
--   $$K(\alpha,\beta)=\inf_{\gamma\in\Pi(\alpha,\beta)}\int k\,d\gamma$$
--
--   for the optimal transport cost, the infimum running over couplings of $\alpha$ and $\beta$. If $\alpha_N\to\alpha$ and $\beta_N\to\beta$ weakly (narrowly), all of them probability measures, then
--
--   $$K(\alpha,\beta)\le\liminf_{N\to\infty}K(\alpha_N,\beta_N).$$
--
--   This is the lower half of the stability of optimal transport costs (Villani 2009, Lemma 4.3 and Theorem 5.20); it is one of the two inequalities behind (86) in Borgonovo–Figalli–Plischke–Savaré, where both marginals ($\nu^N$ and the cell law $\nu^N_{M,h}$) move with $N$.
--
--   **Formalization Note** Weak convergence is `WeakConv`: convergence of $\int f\,d\alpha_N$ for every bounded continuous $f\ge0$. $K$ is `RWPI.SqrtLasso.transportCost`, valued in $[0,+\infty]$.
-- source:
--   C. Villani, Optimal Transport: Old and New (2009), Lemma 4.3 and Theorem 5.20 (stability of optimal transport); used in Borgonovo, Figalli, Plischke, Savaré, Global Sensitivity Analysis via Optimal Transport, Management Science 2025 (authors' manuscript of 7 March 2024), proof of Theorem 21, (86), p. 40.

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSensitivity.Consist

theorem transportCost_le_liminf {𝒴 : Type*}
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (αs βs : ℕ → Measure 𝒴) [∀ N, IsProbabilityMeasure (αs N)]
    [∀ N, IsProbabilityMeasure (βs N)]
    (α β : Measure 𝒴) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : WeakConv αs α) (hβ : WeakConv βs β) :
    RWPI.SqrtLasso.transportCost k α β ≤
      liminf (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop := by sorry

end OTSensitivity.Consist
