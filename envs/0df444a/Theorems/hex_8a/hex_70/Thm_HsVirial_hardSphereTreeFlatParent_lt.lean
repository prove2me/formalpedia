-- Prove2me | Theorems.hex_8a.hex_70.Thm_HsVirial_hardSphereTreeFlatParent_lt
-- name    : HsVirial.hardSphereTreeFlatParent_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:04.138163+00:00
-- url     : https://prove2.me/theorems/8a701053-9e9f-5733-98ce-c39cc891268c
-- title:
--   Hs Virial: hard Sphere Tree Flat Parent lt
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Flat Parent lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L151-L181
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L151-L181

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereTreeFlatParent_lt {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    ∀ q p, hardSphereTreeFlatParent hT q = some p →
      @LT.lt _ (hardSphereTreeFlatIndexOrder hT).toLT p q := by sorry
