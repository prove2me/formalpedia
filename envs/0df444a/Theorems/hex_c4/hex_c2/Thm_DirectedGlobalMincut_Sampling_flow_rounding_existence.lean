-- Prove2me | Theorems.hex_c4.hex_c2.Thm_DirectedGlobalMincut_Sampling_flow_rounding_existence
-- name    : DirectedGlobalMincut.Sampling.flow_rounding_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:58:22.892802+00:00
-- url     : https://prove2.me/theorems/c4c257f3-d7f2-44a6-8d92-70dce1e79786
-- title:
--   Unbiased integral flow rounding exists (Theorem 4.4, mathematical part)
-- statement:
--   Let $H=(V,E,c,d)$ be a finite network with integer vertex demands $d:V\to\mathbb Z$, where positive demand means net inflow. Let $f:E\to\mathbb R_{\ge0}$ be a nonnegative flow that vanishes off the arc set and satisfies the demands:
--
--   $$\sum_{e\in\delta^{\mathrm{in}}(v)}f_e-\sum_{e\in\delta^{\mathrm{out}}(v)}f_e=d(v)\qquad\text{for all }v\in V .$$
--
--   Capacities play no role. Then $f$ is a convex combination of integral flows that satisfy the same demands and round $f$ coordinatewise. That is, there are integral flows $\hat f^{(1)},\dots,\hat f^{(k)}$ and weights $c_1,\dots,c_k\ge0$ with $\sum_i c_i=1$ such that:
--
--   1. each $\hat f^{(i)}$ satisfies the demands $d$ (and is nonnegative and vanishes off the arcs);
--   2. $\lfloor f_e\rfloor\le\hat f^{(i)}_e\le\lceil f_e\rceil$ for every arc $e$ and every $i$;
--   3. $\sum_i c_i\,\hat f^{(i)}_e=f_e$ for every arc $e$.
--
--   Equivalently, sampling $\hat f^{(i)}$ with probability $c_i$ is an integral rounding $\hat f$ of $f$ that satisfies the demands, with $\mathbb E[\hat f_e]=f_e$ and $\lfloor f_e\rfloor\le\hat f_e\le\lceil f_e\rceil$. These are exactly the distributional guarantees of Theorem 4.4 (Kang–Payor flow rounding), stated without the $O(|E|\log|V|)$ running time. In the paper this rounding turns the fractional support-mixing flow into the integral flow of Lemma 3.1. Rounded values may exceed fractional capacities, which is why the conclusion makes no capacity claim.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 4.4 (Flow rounding, [KP15]), p. 10, distributional guarantees 1-2 without the running time; Kang and Payor, Flow Rounding, arXiv:1507.08139, Sec. 3.3; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem flow_rounding_existence {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (H : Network V A) (f : A → ℝ) (hf : DemandFlow H f) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (g : Fin k → A → ℤ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, DemandFlow H (fun e => (g i e : ℝ)) ∧ ∀ e, ⌊f e⌋ ≤ g i e ∧ g i e ≤ ⌈f e⌉) ∧
      ∀ e, ∑ i, c i * (g i e : ℝ) = f e := by sorry

end DirectedGlobalMincut.Sampling
