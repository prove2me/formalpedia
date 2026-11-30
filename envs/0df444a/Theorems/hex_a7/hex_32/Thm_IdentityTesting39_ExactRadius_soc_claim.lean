-- Prove2me | Theorems.hex_a7.hex_32.Thm_IdentityTesting39_ExactRadius_soc_claim
-- name    : IdentityTesting39.ExactRadius.soc_claim
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:20:01.530816+00:00
-- url     : https://prove2.me/theorems/a7326856-294f-55cc-abee-1e3fac8ed6cf
-- title:
--   Explicit linear-size second-order-cone programs represent the moment programs
-- statement:
--   There is an absolute constant $K>0$ with the following property. Let $q$ be a probability vector on a finite label set $\iota$ with $k=|\iota|$ labels, let $i_0$ be a largest label, let $\varepsilon$ be a nonempty strict radius, and let $n>0$. For each applicable branch $B$ (the all-coordinate program $A_n$ when $q_{i_0}<1/8$; the excess program $J_n^+$ when $1/8\le q_{i_0}<1$; the deficit program $J_n^-$ when moreover $\varepsilon\le 1-q_{i_0}$), the explicit second-order-cone program built from $q,\varepsilon,n$ (coordinate moments $r_i,w_i,e_i$, split variables $z_i,s_{1,i},s_{2,i}$, cost epigraphs $t_i\ge T_{q_i}(r_i)$, $f_i\ge\Phi_{q_i}(w_i)$, and a common objective $u$) satisfies:
--
--   1. its number of variables, its number of constraints and its total cone dimension are each at most $Kk$;
--   2. its minimum is attained and equals the moment-program value
--
--   $$\min\max\Bigl\{n\sum_i T_{q_i}(r_i),\ n^2\sum_{i\in I}\Phi_{q_i}(w_i)\Bigr\}.$$
--
--   This is the size and explicit cone-representation clause of Theorem 2.1; it rests on the exact scalar cone description (2) and on attainment of the moment minima.
--
--   **Formalization Note** The cone program is the definition `explicitSOC`; rotated cones $x^2\le yz$, $y,z\ge0$ are encoded as $\|(2x,y-z)\|_2\le y+z$.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, Theorem 2.1 (printed p.3, PDF p.4) size/SOC clause; §3 display (2) (printed p.4); §11 first paragraph (printed p.14)

import Definitions.hex_77.hex_90.Def_IdentityTesting39_ExactRadius_SecondOrderCone

namespace IdentityTesting39.ExactRadius

/-- §3 and §11, printed pp.4 and 14 / PDF pp.5 and 15: the explicit SOC programs. -/
theorem soc_claim :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      ∀ n : ℝ, 0 < n → ∀ B : Branch ι, Applicable q ε i₀ B → SOCClaim K q ε n B := by sorry

end IdentityTesting39.ExactRadius
