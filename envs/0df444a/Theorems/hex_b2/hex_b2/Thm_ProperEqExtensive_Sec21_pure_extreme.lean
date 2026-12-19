-- Prove2me | Theorems.hex_b2.hex_b2.Thm_ProperEqExtensive_Sec21_pure_extreme
-- name    : ProperEqExtensive.Sec21.pure_extreme
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:40:13.749709+00:00
-- url     : https://prove2.me/theorems/b2b2beba-887c-5908-955b-344f500e99e6
-- title:
--   Pure sequence-form strategies are vertices of the sequence-form polytope
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem,
--
--   $$X=\{x : x[\varnothing]=1,\ x[p_j]=\textstyle\sum_{a\in A_j}x[ja]\ \text{for all } j,\ x\ge0\},$$
--
--   and let $S\subset\{0,1\}^{\Sigma}$ be its pure strategies, the $0/1$ points of $X$. Every pure strategy is an extreme point (vertex) of $X$:
--
--   $$S\subseteq\operatorname{ext}X .$$
--
--   Section 2.1 uses the fact that the pure sequence-form strategies are vertices of $X$ to view an extensive-form game as a polytope game whose vertex sets are $S_i$. This is the inclusion "pure $\Rightarrow$ vertex".
--
--   **Formalization Note** The pure strategies are `TFDP.pure`, the polytope is `TFDP.seqPoly`, and `Set.extremePoints` is Mathlib's notion of extreme point.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): pure strategies S_i as the vertices of the sequence-form polytope X_i.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem pure_extreme (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ Set.extremePoints ℝ T.seqPoly := by sorry

end ProperEqExtensive.Sec21
