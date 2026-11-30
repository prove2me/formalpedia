-- Prove2me | Theorems.hex_8e.hex_8e.Thm_HsVirial_hardSphereNBCRegion_flatten_volume
-- name    : HsVirial.hardSphereNBCRegion_flatten_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:57.817873+00:00
-- url     : https://prove2.me/theorems/8e8e1700-18cf-55e0-bcfd-774914fae40c
-- title:
--   Hs Virial: hard Sphere NBCRegion flatten volume
-- statement:
--   In particular, every measurable NBC region has the same volume after the
--   coordinate flattening.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L104-L117
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L104-L117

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

theorem HsVirial.hardSphereNBCRegion_flatten_volume
    {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d))))
        (hardSphereFlattenEquiv k d ''
          nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := d)) T) =
      (volume : Measure (HardSphereConfiguration k d))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T) := by sorry
