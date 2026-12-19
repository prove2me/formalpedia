-- Prove2me | Theorems.hex_93.hex_a6.Thm_RobustTechReg_lemma_10_finite
-- name    : RobustTechReg.lemma_10_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:20:52.674645+00:00
-- url     : https://prove2.me/theorems/93a66cab-4f89-554a-b591-abd80b6b77fe
-- title:
--   Lemma 10 (finite $\mathcal L$): (N*) has a direct and extremal solution
-- statement:
--   **Lemma 10 on a finite technology space.** Let $\mathcal L$ be a finite technology space with top level $L$, let $\mu_0\in[0,1]$ be the prior, $V$ the principal's payoff, and $U_\varphi=g\circ V$ for a strictly increasing $g$. Nature's problem (N*) minimizes $\int V(\mu,l)\,f(d\mu,dl)$ over distributions $f\in\Delta([0,1]\times\mathcal L)$ subject to
--
--   1. [Martingale] $\int\mu\,df=\mu_0$;
--   2. [OC-C] $\int_{l>s}U_\varphi(\mu,l)\,df\ge\int_{l>s}U_\varphi(\mu,s)\,df$ for every $s\in\mathcal L$;
--   3. [OC-S] $\mu\le\mu^*_{U_\varphi}(l)$ for every $(\mu,l)\in\operatorname{supp}f$, with the convention $\mu^*_{U_\varphi}(L)=1$.
--
--   Then (N*) has a solution $f$ in the class $E$ of *direct and extremal* distributions:
--   $$
--   \operatorname{supp} f\subseteq\big(\{0,\mu^*_{U_\varphi}(l)\}\times[0,L)\big)\cup\big(\{0,1\}\times\{L\}\big).
--   $$
--
--   On a finite $\mathcal L$ this is the reduction of Nature's problem used in Step 1 of the proof of Theorem 4 (i): Nature may be taken to send the agent only to the extreme beliefs $0$ and $\mu^*_{U_\varphi}(l)$.
--
--   **Formalization Note** The statement assumes neither convexity of $g$ nor monotonicity or right-continuity of the weak-optimism path. On a finite $\mathcal L$ the existence argument does not need them: (N*) is linear in $f$, and all integrands are affine in $\mu$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix B.1, Lemma 10, p. 74 (Nature's problem (N*), p. 73)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma_10_finite (L : TechSpace) (hfin : L.carrier.Finite) (μ₀ : ℝ)
    (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff) (hv : IsPrincipalPayoff v) (g : ℝ → ℝ)
    (hg : StrictMono g) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry
end RobustTechReg
