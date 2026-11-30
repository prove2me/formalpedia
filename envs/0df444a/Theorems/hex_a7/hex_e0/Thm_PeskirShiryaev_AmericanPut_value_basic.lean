-- Prove2me | Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
-- name    : PeskirShiryaev.AmericanPut.value_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:14.640339+00:00
-- url     : https://prove2.me/theorems/a7e061e9-4804-4991-bc63-d3c22c13920c
-- title:
--   Basic properties of the American put value function
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). The value function has the following properties.
--
--   1. $V(t,x)\ge G(x)$ and $V(t,x)\le K$ for all real $t$ and $x>0$.
--   2. $V(t,x)=G(x)$ when $t\ge T$ and $x>0$.
--   3. $t\mapsto V(t,x)$ is nonincreasing for $x>0$.
--   4. $x\mapsto V(t,x)$ is convex on $(0,\infty)$ and $1$-Lipschitz there: $|V(t,x)-V(t,y)|\le|x-y|$.
--   5. $(t,x)\mapsto V(t,x)$ is continuous on $[0,T]\times(0,\infty)$.
--   6. $V(t,x)>0$ whenever $t<T$ and $x>0$.
--
--   These are the facts (25.2.31), (25.2.33), (25.2.34) and the continuity statement of paragraph 3 of Section 25.2.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, paragraphs 2-3 and (25.2.31)-(25.2.34), pp. 380-384

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem value_basic {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    (∀ t x : ℝ, 0 < x → M.payoff x ≤ M.value t x) ∧
    (∀ t x : ℝ, 0 < x → M.value t x ≤ M.K) ∧
    (∀ t x : ℝ, M.T ≤ t → 0 < x → M.value t x = M.payoff x) ∧
    (∀ t t' x : ℝ, t ≤ t' → 0 < x → M.value t' x ≤ M.value t x) ∧
    (∀ t : ℝ, ConvexOn ℝ (Set.Ioi 0) (M.value t)) ∧
    (∀ t x y : ℝ, 0 < x → 0 < y → |M.value t x - M.value t y| ≤ |x - y|) ∧
    ContinuousOn (fun p : ℝ × ℝ => M.value p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) ∧
    (∀ t x : ℝ, t < M.T → 0 < x → 0 < M.value t x) := by sorry

end PeskirShiryaev.AmericanPut
