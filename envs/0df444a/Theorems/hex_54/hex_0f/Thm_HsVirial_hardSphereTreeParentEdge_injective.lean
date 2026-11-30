-- Prove2me | Theorems.hex_54.hex_0f.Thm_HsVirial_hardSphereTreeParentEdge_injective
-- name    : HsVirial.hardSphereTreeParentEdge_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:27.176699+00:00
-- url     : https://prove2.me/theorems/540ff6e4-13e6-53da-ae51-a134f8f7042a
-- title:
--   Hs Virial: hard Sphere Tree Parent Edge injective
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent Edge injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L27-L46
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L27-L46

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

theorem HsVirial.hardSphereTreeParentEdge_injective {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    Function.Injective (hardSphereTreeParentEdge hT) := by sorry
