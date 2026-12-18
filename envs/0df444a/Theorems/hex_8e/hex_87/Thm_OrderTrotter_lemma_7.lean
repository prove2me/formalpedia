-- Prove2me | Theorems.hex_8e.hex_87.Thm_OrderTrotter_lemma_7
-- name    : OrderTrotter.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:10.307581+00:00
-- url     : https://prove2.me/theorems/8e87c72f-b80f-5734-9ead-430231cfcd62
-- title:
--   Lemma 7: the minimum mean weight of a walk with $N$ edges converges to the minimum cycle mean, attained by repeating a minimum-mean cycle
-- statement:
--   Let $(V,E)$ be a finite directed multigraph (source and target maps $E\to V$) with real edge weights $w$ that contains a closed walk. Let $\lambda^*$ be the minimum cycle mean (the least mean weight of a closed walk; it is attained by a simple cycle) and $m_N$ the minimum mean weight $\frac1N\sum_i w(e_i)$ of a walk with exactly $N$ edges. Then (i) $m_N\to\lambda^*$ as $N\to\infty$; (ii) there is a closed walk $C$ of mean weight $\lambda^*$ such that the walks formed by the first $N$ edges of $C,C,C,\dots$ have mean weight tending to $\lambda^*$. The de Bruijn graphs of Definitions 8 and 9 (walks of $n-p$ edges are ordering patterns) are instances.
--
--   Differences from the source:
--   - generalization: the de Bruijn graph of Definition 8 (or 9) with weights f_{H,p} (|f_p|), walks of length n − p → any finite directed multigraph with a cycle and any real weights; walks with N edges, N → ∞; reason: the de Bruijn graphs are finite digraphs with cycles and real weights; N = n − p
--   - encoding: minimum cycle mean (over cycles) → sInf of the mean weights of closed walks with at least one edge; reason: every closed walk splits into simple cycles, so the infimum equals the minimum over simple cycles; clause (ii) asserts that it is attained
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 7, p. 14

import Mathlib
import Definitions.hex_0a.hex_22.Def_OrderTrotter_Digraph

set_option autoImplicit false

open Filter Topology

namespace OrderTrotter

/-- Lemma 7 (arXiv:2610.03672v1, p. 14), for any finite weighted directed (multi)graph that has a
cycle (the de Bruijn graphs of Definitions 8 and 9 are instances; their walks of `n − p` edges are
the ordering patterns). (i) As `N → ∞`, the minimum mean weight of a walk with `N` edges converges
to the minimum cycle mean `λ*`. (ii) Repeating a minimum-mean-weight cycle attains this value
asymptotically: there is a closed walk `C` of mean weight `λ*` such that the walks formed by the
first `N` edges of `C, C, C, …` have mean weight tending to `λ*`. -/
theorem lemma_7 {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) (w : E → ℝ)
    (hcyc : ∃ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e) :
    Tendsto (fun N : ℕ => minWalkMean src tgt w N) atTop (𝓝 (minCycleMean src tgt w)) ∧
    ∃ (N₀ : ℕ) (C : Fin N₀ → E) (hN₀ : 0 < N₀),
      IsClosedWalk src tgt C ∧ walkMean w C = minCycleMean src tgt w ∧
      (∀ N, IsWalk src tgt (repeatWalk C hN₀ N)) ∧
      Tendsto (fun N : ℕ => walkMean w (repeatWalk C hN₀ N)) atTop
        (𝓝 (minCycleMean src tgt w)) := by sorry

end OrderTrotter
