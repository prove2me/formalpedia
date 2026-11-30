-- Prove2me | Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:53:46.583244+00:00
-- url     : https://prove2.me/theorems/67e818c4-f069-56de-b71c-0f11c0214181
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map apply
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Subdiv Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L101-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L101-L104

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    affineSubdivMap n π x j =
      ∑ k : Fin (n + 1), x k * prefixBarycenter n π k j := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
