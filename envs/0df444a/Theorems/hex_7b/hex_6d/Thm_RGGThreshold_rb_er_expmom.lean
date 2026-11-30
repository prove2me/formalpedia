-- Prove2me | Theorems.hex_7b.hex_6d.Thm_RGGThreshold_rb_er_expmom
-- name    : RGGThreshold.rb_er_expmom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:46.740693+00:00
-- url     : https://prove2.me/theorems/7b6d9cf3-a459-528b-9ee6-527c7c8b135b
-- title:
--   Exponential moments of signed subgraph counts in $G(n,p)$
-- statement:
--   For every $K>0$ there are $c_0>0$ and $M$ such that for all large $n$, all $p\in[n^{-1/5},1/3]$ and all reals $\theta_1,\theta_2,\theta_3$ with $|\theta_1|\le c_0(np)^{-3/2}$ and $|\theta_2|,|\theta_3|\le c_0(np)^{-3}$,
--
--   $$\mathbb E_{H\sim G(n,p)}\Big[\mathbf 1\{H\in\mathcal E_w(K)\}\exp\big(\theta_1N_\triangle(H)+\theta_2N_\square(H)+\theta_3N_\diamond(H)\big)\Big]\le M .$$
--
--   $N_\triangle,N_\square,N_\diamond$ are the signed counts of triangles, 4-cycles and diamonds.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Theorem 1.2 (replacement of the event $\mathcal D$ of Definition 3.1)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

open Classical in
theorem rb_er_expmom : ∀ K : ℝ, 0 < K → ∃ c₀ M : ℝ, 0 < c₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ θ₁ θ₂ θ₃ : ℝ, |θ₁| ≤ c₀ / ((n : ℝ) * p) ^ (3 / 2 : ℝ) → |θ₂| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    |θ₃| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    ∑ H : SimpleGraph (Fin n), (if InEw K n p H then RGGDetect.erWeight p H *
      Real.exp (θ₁ * signedTri p H Finset.univ + θ₂ * signedC4 p H Finset.univ +
        θ₃ * signedDia p H Finset.univ) else 0) ≤ M := by sorry

end RGGThreshold
