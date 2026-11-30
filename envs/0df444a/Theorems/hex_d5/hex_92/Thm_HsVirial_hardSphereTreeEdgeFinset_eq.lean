-- Prove2me | Theorems.hex_d5.hex_92.Thm_HsVirial_hardSphereTreeEdgeFinset_eq
-- name    : HsVirial.hardSphereTreeEdgeFinset_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:00.948056+00:00
-- url     : https://prove2.me/theorems/d592e3cd-ca7c-5b09-a59a-a68f6b600a77
-- title:
--   Hs Virial: hard Sphere Tree Edge Finset eq
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Edge Finset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L70-L81
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L70-L81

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

theorem HsVirial.hardSphereTreeEdgeFinset_eq {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    graphEdgeFinset (hardSphereTreeGraph T) = T := by sorry
