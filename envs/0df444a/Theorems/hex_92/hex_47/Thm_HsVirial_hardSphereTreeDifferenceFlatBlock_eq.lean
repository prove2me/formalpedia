-- Prove2me | Theorems.hex_92.hex_47.Thm_HsVirial_hardSphereTreeDifferenceFlatBlock_eq
-- name    : HsVirial.hardSphereTreeDifferenceFlatBlock_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:11.492378+00:00
-- url     : https://prove2.me/theorems/9247ae56-f3a0-5807-8d56-35954c25a593
-- title:
--   Hs Virial: hard Sphere Tree Difference Flat Block eq
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Difference Flat Block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L949-L976
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L949-L976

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

theorem HsVirial.hardSphereTreeDifferenceFlatBlock_eq {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (r : HardSphereConfiguration k 3) (i : Fin (k - 1)) :
    (fun a => hardSphereTreeFlatDifferenceLinearMap hT
      (hardSphereCoordinateEquiv k r) (i, a)) =
      (fun a => hardSphereTreeDifference hT r i a) := by sorry
