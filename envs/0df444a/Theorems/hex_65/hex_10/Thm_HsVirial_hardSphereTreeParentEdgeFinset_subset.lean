-- Prove2me | Theorems.hex_65.hex_10.Thm_HsVirial_hardSphereTreeParentEdgeFinset_subset
-- name    : HsVirial.hardSphereTreeParentEdgeFinset_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:27.789701+00:00
-- url     : https://prove2.me/theorems/6510ae7c-ec1e-5752-86fe-8393e97149f8
-- title:
--   Hs Virial: hard Sphere Tree Parent Edge Finset subset
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent Edge Finset subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L53-L59
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L53-L59

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereTreeParentEdgeFinset_subset {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeParentEdgeFinset hT ⊆ T := by sorry
