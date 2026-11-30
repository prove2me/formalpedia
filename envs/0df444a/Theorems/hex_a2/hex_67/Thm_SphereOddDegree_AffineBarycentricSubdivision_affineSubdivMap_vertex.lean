-- Prove2me | Theorems.hex_a2.hex_67.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_vertex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:50.799303+00:00
-- url     : https://prove2.me/theorems/a2674c86-50df-4f03-8bce-efd8503b305c
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map vertex
-- statement:
--   The affine map sends the `k`-th vertex of the domain simplex to the
--   `k`-th prefix barycenter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L108-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L108-L119

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_vertex (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    affineSubdivMap n π (stdSimplex.vertex (S := ℝ) k) = prefixBarycenter n π k := by sorry
