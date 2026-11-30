-- Prove2me | Theorems.hex_6f.hex_d0.Thm_SphereOddDegree_edge_vtx_zero
-- name    : SphereOddDegree.edge_vtx_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:56:08.295629+00:00
-- url     : https://prove2.me/theorems/6fd0b2bc-ce0f-4318-ac47-9faaa0eae2c0
-- title:
--   Sphere Odd Degree: edge vtx zero
-- statement:
--   The `0`-vertex of `Δ[1]`, pushed along the singular edge, is the const-valued
--   singular map at `0 ∈ I`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L134-L156
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L134-L156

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

theorem SphereOddDegree.edge_vtx_zero (X : TopCat.{0}) :
    vtx (TopCat.toSSet.obj X) 0 ≫ edge = TopCat.toSSet.map (constI X 0) := by sorry
