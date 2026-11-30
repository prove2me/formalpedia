-- Prove2me | Theorems.hex_70.hex_9c.Thm_HsVirial_measurePreserving_hardSphereFlattenEquiv
-- name    : HsVirial.measurePreserving_hardSphereFlattenEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:53.801676+00:00
-- url     : https://prove2.me/theorems/709c206a-0dcc-5a38-bcc3-8632789ebf1c
-- title:
--   Hs Virial: measure Preserving hard Sphere Flatten Equiv
-- statement:
--   The coordinate flattening preserves the canonical product Lebesgue measure
--   on the anchored configuration space.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L59-L90
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L59-L90

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereFlattenEquiv (k d : Nat) :
    MeasurePreserving (hardSphereFlattenEquiv k d)
      (volume : Measure (HardSphereConfiguration k d))
      (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d)))) := by sorry
