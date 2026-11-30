-- Prove2me | Theorems.hex_50.hex_57.Thm_SubdetDiameter_Gauss_adj_mem_extremePoints
-- name    : SubdetDiameter.Gauss.adj_mem_extremePoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:04.684975+00:00
-- url     : https://prove2.me/theorems/50575a3b-219a-517a-825e-c863951e915c
-- title:
--   The endpoints of an edge are vertices
-- statement:
--   Let $P$ be a subset of a real vector space and let $u\neq v$ be such that the segment $[u,v]$ is an extreme subset of $P$ (the definition of an edge of $P$ in the Hirsch model). Then both endpoints $u$ and $v$ are extreme points of $P$.
--
--   So breadth-first search along edges, starting at a vertex, only ever visits vertices of the polytope.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 1 (polyhedral graph: edges join vertices)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem adj_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (u v : E)
    (h : Hirsch.Adj P u v) :
    u ∈ Set.extremePoints ℝ P ∧ v ∈ Set.extremePoints ℝ P := by sorry

end SubdetDiameter.Gauss
