-- Prove2me | Theorems.hex_db.hex_03.Thm_ScreeningTollsDamages_corollary_3
-- name    : ScreeningTollsDamages.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:10.150932+00:00
-- url     : https://prove2.me/theorems/db0321a5-dce1-59b9-83ec-3f91604774b0
-- title:
--   Corollary 3 — with heterogeneous toll costs and $s_A+s_B=1$, a positive weighted boundary covariance (20) makes damages optimal
-- statement:
--   In the heterogeneous toll-cost model of Section 7 with $\bar v := 1/\underline r$, suppose $g$ is strictly positive on the interior of the type space, $g$ and $\lambda g$ are Lipschitz continuous, $s_A, s_B > 0$, $s_A + s_B = 1$, and the market-clearing toll for good $B$ (under $G$) satisfies $0 < c_B^* < \bar v$. If for some $\tilde b \in (c_B^*, \bar v)$ the covariance of $\int_0^{\hat b - c_B^*} \lambda(\hat v, \hat b) g(\hat v, \hat b)\,d\hat v / g(\hat b - c_B^*, \hat b)$ and $(\tilde b - \hat b)_+$ under the probability measure on $[c_B^*, \bar v]$ with density proportional to $g(\hat b - c_B^*, \hat b)$ is positive (20), then damages are optimal for the transformed objective (19).
--
--   Differences from the source:
--   - generalization: damages are optimal → some feasible mechanism has a strictly larger objective than every feasible mechanism that does not use damages; reason: this implies that every optimal mechanism (if one exists) uses damages without presupposing that an optimum exists; it is what the proof (the Theorem 2 / Corollary 1 argument with welfare weighted by λg, p. 28) establishes: a damaged mechanism strictly improves on the market-clearing toll mechanism, the best undamaged one
--   - encoding: the conditional covariance in (20) → E[Rh] − E[R]E[h] with E[φ] = ∫_{c_B*}^{v̄} φ(b̂) g(b̂ − c_B*, b̂) db̂ / ∫_{c_B*}^{v̄} g(b̂ − c_B*, b̂) db̂; reason: this is the covariance under the stated probability measure
--   - encoding: the transformed model: G, g, λ(â, b̂) = E[r | a/r = â, b/r = b̂] → G = image of F̃ under (a,b,r) ↦ (a/r, b/r) equals the density-g measure on [0, v̄]²; λ any version of the conditional expectation; mechanisms on [0, v̄]² with supply measured under G; reason: the reformulation of pp. 27-28
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Corollary 3, p. 28

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Definitions.hex_10.hex_2a.Def_ScreeningTollsDamages_TollCostModel

namespace ScreeningTollsDamages

open Mechanism

/-- **Corollary 3** (arXiv:2508.04456v6, Corollary 3, p. 28). Let `v̄ := 1/r̲`. Suppose that `g` is
strictly positive on the interior of the type space, that `g` and `λg` are Lipschitz continuous,
that the market-clearing toll for good `B` satisfies `0 < c_B^* < v̄`, and that `s_A + s_B = 1`.
Then damages are optimal if, for some `b̃ ∈ (c_B^*, v̄)`,
`Cov(∫_0^{b̂ − c_B^*} λ(v̂, b̂) g(v̂, b̂) dv̂ / g(b̂ − c_B^*, b̂), (b̃ − b̂)₊ | â = b̂ − c_B^*) > 0` (20),
the conditional covariance taken with respect to the probability measure on `[c_B^*, v̄]` with
density proportional to `g(b̂ − c_B^*, b̂)`.

**Formalization Note** Section 7 model (`TollCostModel`, pp. 27-28), `γ = 0`, transformed
objective (19) `∫ λ u dG` over feasible mechanisms on `[0, v̄]²` with supply measured under `G`;
`s_A, s_B > 0`; `(c_A^*, c_B^*)` are market-clearing tolls under `G`. "Damages are optimal": some
feasible mechanism has a strictly larger objective (19) than every feasible mechanism without
damages. -/
theorem corollary_3 (Ftil : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (rlo rhi : ℝ)
    (g lam : ℝ → ℝ → ℝ) (hmod : TollCostModel Ftil rlo rhi g lam) (sA sB : ℝ)
    (hsA : 0 < sA) (hsB : 0 < sB) (hsum : sA + sB = 1)
    (hg : ∀ p ∈ Set.Ioo 0 (1 / rlo) ×ˢ Set.Ioo 0 (1 / rlo), 0 < g p.1 p.2)
    (hgL : ∃ K : NNReal, LipschitzOnWith K (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare (1 / rlo)))
    (hlgL : ∃ K : NNReal,
      LipschitzOnWith K (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) (typeSquare (1 / rlo)))
    (cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB cA cB)
    (hcB : 0 < cB) (hcB1 : cB < 1 / rlo) (bt : ℝ) (hbt : cB < bt) (hbt1 : bt < 1 / rlo)
    (h20 : 0 < condCov (fun b => g (b - cB) b) (fun b => wAntiHazardA g lam (b - cB) b)
      (fun b => max (bt - b) 0) cB (1 / rlo)) :
    DamagesOptimal (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB
      (fun q => lam q.1 q.2) 0 := by sorry

end ScreeningTollsDamages
