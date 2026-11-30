-- Prove2me | Theorems.hex_6c.hex_2a.Thm_HsVirial_measurePreserving_hardSphereBlockCoordinateEquiv
-- name    : HsVirial.measurePreserving_hardSphereBlockCoordinateEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:03.125999+00:00
-- url     : https://prove2.me/theorems/6c2a1e0a-d733-539a-8f4a-331c18cacded
-- title:
--   Hs Virial: measure Preserving hard Sphere Block Coordinate Equiv
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Block Coordinate Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L790-L856
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L790-L856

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

theorem HsVirial.measurePreserving_hardSphereBlockCoordinateEquiv (m q : Nat) :
    MeasurePreserving (hardSphereBlockCoordinateEquiv m q)
      (volume : Measure (Fin (m * 2 + q) → HSPosition 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))) := by sorry
