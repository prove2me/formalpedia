-- Prove2me | Theorems.hex_87.hex_0a.Thm_HsVirial_hardSphereTreeParentEdgeFinset_card
-- name    : HsVirial.hardSphereTreeParentEdgeFinset_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:59.904822+00:00
-- url     : https://prove2.me/theorems/870a0e89-bf57-5ed4-b4b6-ae31839f28ff
-- title:
--   Hs Virial: hard Sphere Tree Parent Edge Finset card
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent Edge Finset card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L61-L68
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L61-L68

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

theorem HsVirial.hardSphereTreeParentEdgeFinset_card {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (hardSphereTreeParentEdgeFinset hT).card = k - 1 := by sorry
