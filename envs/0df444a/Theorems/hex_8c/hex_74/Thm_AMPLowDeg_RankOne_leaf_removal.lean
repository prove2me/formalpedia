-- Prove2me | Theorems.hex_8c.hex_74.Thm_AMPLowDeg_RankOne_leaf_removal
-- name    : AMPLowDeg.RankOne.leaf_removal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:32.162392+00:00
-- url     : https://prove2.me/theorems/8c742841-83dd-53eb-8a9b-00026b06928d
-- title:
--   Leaf removal for graph cumulants (general root)
-- statement:
--   Let $s>0$, let $r$ be the root, and suppose $v\neq r$ has degree one in $\alpha$ with incident edge $\{v,w\}$. Writing $\alpha-v$ for $\alpha$ with that edge deleted, the map $t\mapsto C_{\alpha-v}(h_{w\leftarrow t})$ is differentiable at $h_w$ and
--
--   $$C_\alpha(h)=\eta(h_v)\,\partial_{h_w}C_{\alpha-v}(h).$$
--
--   This is Lemma 4.1 with an arbitrary root vertex.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 4.1, eq. (4.4), p. 11

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem leaf_removal (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (r : Fin n) (s : ℝ)
    (hs : 0 < s) (α : Edge n → ℕ) (v w : Fin n) (hv : v ≠ r) (hdeg : deg α v = 1)
    (hvw : 0 < α (mkEdge v w)) (h : Fin n → ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => Ccum π s r
        (Function.update α (mkEdge v w) (α (mkEdge v w) - 1)) (Function.update h w t)) d (h w) ∧
      Ccum π s r α h = eta π s (h v) * d := by sorry

end AMPLowDeg.RankOne
