-- Prove2me | Theorems.hex_93.hex_07.Thm_SphereOddDegree_edge_vtx_one
-- name    : SphereOddDegree.edge_vtx_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:59.478865+00:00
-- url     : https://prove2.me/theorems/9307492e-2f9d-4ea8-b690-efc28c49a472
-- title:
--   Sphere Odd Degree: edge vtx one
-- statement:
--   The `1`-vertex of `Δ[1]`, pushed along the singular edge, is the const-valued
--   singular map at `1 ∈ I`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L160-L182
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L160-L182

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree

theorem SphereOddDegree.edge_vtx_one (X : TopCat.{0}) :
    vtx (TopCat.toSSet.obj X) 1 ≫ edge = TopCat.toSSet.map (constI X 1) := by sorry
