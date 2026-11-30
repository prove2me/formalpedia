-- Prove2me | Theorems.hex_bc.hex_26.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:49.997918+00:00
-- url     : https://prove2.me/theorems/bc260f50-92af-4f03-a2f7-6bcde5a8e048
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter zero
-- statement:
--   The first prefix barycenter is the first permuted vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L131-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L131-L140

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_zero (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    prefixBarycenter n π 0 = stdSimplex.vertex (S := ℝ) (π 0) := by sorry
