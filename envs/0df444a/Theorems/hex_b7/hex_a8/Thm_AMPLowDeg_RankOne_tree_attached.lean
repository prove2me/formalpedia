-- Prove2me | Theorems.hex_b7.hex_a8.Thm_AMPLowDeg_RankOne_tree_attached
-- name    : AMPLowDeg.RankOne.tree_attached
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:38.810133+00:00
-- url     : https://prove2.me/theorems/b7a8854f-6f0a-5b40-9c32-3e55665db04b
-- title:
--   Rooted trees are forests attached to the root
-- statement:
--   If $\alpha$ is a tree ($\alpha\neq0$ connected with $|\alpha|=|V(\alpha)|-1$) containing the root $r$, then $\alpha$ is a forest attached to $\{r\}$: it can be built from the root by successively adding pendant edges.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, proof of Lemma 2.4, p. 13

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem tree_attached (n : ℕ) (r : Fin n) (α : Edge n → ℕ) (hα : InTrees α)
    (hr : r ∈ vertexSet α) : Attached {r} α := by sorry

end AMPLowDeg.RankOne
