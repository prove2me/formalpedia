-- Prove2me | Theorems.hex_84.hex_75.Thm_RobustTechReg_lemma_10_interval
-- name    : RobustTechReg.lemma_10_interval
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-19T13:21:01.8235+00:00
-- url     : https://prove2.me/theorems/84752c9c-9f23-5de6-bdc2-25a32991a2e0
-- title:
--   Lemma 10 (interval $\mathcal L$): (N*) has a direct and extremal solution
-- statement:
--   **Lemma 10 on an interval technology space.** Let $\mathcal L=[a,b]$ with top level $L=b$, let $\mu_0\in[0,1]$ be the prior, $V$ the principal's payoff, and $U_\varphi=g\circ V$ for a strictly increasing convex $g$, such that the weak-optimism path for $U_\varphi$ at $\mu_0$ is nondecreasing and right-continuous. Nature's problem (N*) minimizes $\int V(\mu,l)\,f(d\mu,dl)$ over $f\in\Delta([0,1]\times\mathcal L)$ subject to
--
--   1. [Martingale] $\int\mu\,df=\mu_0$;
--   2. [OC-C] $\int_{l>s}U_\varphi(\mu,l)\,df\ge\int_{l>s}U_\varphi(\mu,s)\,df$ for every $s\in\mathcal L$;
--   3. [OC-S] $\mu\le\mu^*_{U_\varphi}(l)$ for every $(\mu,l)\in\operatorname{supp}f$, with $\mu^*_{U_\varphi}(L)=1$.
--
--   Then (N*) has a solution $f$ with
--   $$
--   \operatorname{supp} f\subseteq\big(\{0,\mu^*_{U_\varphi}(l)\}\times[0,L)\big)\cup\big(\{0,1\}\times\{L\}\big).
--   $$
--
--   This is the continuum case of Lemma 10. Together with the finite case it gives Lemma 10 for every technology space, since a technology space is finite or a closed interval.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix B.1, Lemma 10, p. 74 (Nature's problem (N*), p. 73)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma_10_interval (L : TechSpace) (a b : ℝ) (hab : a ≤ b) (hL : L.carrier = Set.Icc a b)
    (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry
end RobustTechReg
