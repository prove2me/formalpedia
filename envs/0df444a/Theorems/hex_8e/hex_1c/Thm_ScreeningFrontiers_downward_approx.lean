-- Prove2me | Theorems.hex_8e.hex_1c.Thm_ScreeningFrontiers_downward_approx
-- name    : ScreeningFrontiers.downward_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:54.40072+00:00
-- url     : https://prove2.me/theorems/8e1c081b-fac5-5024-8ee9-ac5b893ade09
-- title:
--   Downward sufficiency up to ε
-- statement:
--   Let $A, T \subseteq \mathbb R$ be compact. Suppose $v(a,t)$ is continuous on $A \times T$, nondecreasing in $t$, and has strictly increasing differences on $A \times T$. Let $\mu$ be a type distribution on $T$ and $\lambda$ a redistributive welfare weight.
--
--   Let $(a,p) : T \to A \times \mathbb R$ be a measurable mechanism with integrable value and payment that satisfies all downward IC constraints and all IR constraints. Then for every $\varepsilon > 0$ some measurable mechanism into $A$ that satisfies **all** IC and IR constraints has objective at least the objective of $(a,p)$ minus $\varepsilon$.
--
--   Together with the existence of an optimal IC mechanism, this gives Theorem 5. The proof discretizes the types and applies the finite downward sufficiency lemmas (Lemmas 2–3). It then extends the finite mechanism back to all types.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 5 (Downward Sufficiency), p. 25; approximation argument, Appendix A.1.3, pp. 54–55

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Downward sufficiency up to ε** (arXiv:2602.20087v2, Theorem 5, p. 25, approximation step of
Appendix A.1.3). Under the hypotheses of Theorem 5, every regular mechanism `(a,p) : T → A × ℝ`
satisfying the downward IC and IR constraints is approximated, to within any `ε > 0`, by a
regular mechanism into `A` that satisfies all IC and IR constraints. -/
theorem downward_approx (A T : Set ℝ) (hA : IsCompact A) (hT : IsCompact T) (v : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ T))
    (hmono : ∀ a ∈ A, MonotoneOn (v a) T)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (m : Mech ℝ) (hreg : Regular v μ m) (hran : RangeIn T A m)
    (hdic : DownwardIC v T m) (hir : IR v T m) (ε : ℝ) (hε : 0 < ε) :
    ∃ m' : Mech ℝ, Feasible v T A μ m' ∧ objective v μ lam m - ε ≤ objective v μ lam m' := by sorry

end ScreeningFrontiers
