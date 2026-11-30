-- Prove2me | Theorems.hex_4f.hex_0b.Thm_HsVirial_hardSphereNBCVolumeFlat_eq
-- name    : HsVirial.hardSphereNBCVolumeFlat_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:58.941707+00:00
-- url     : https://prove2.me/theorems/4f0b3808-a52d-5334-b29e-1125db72b4d5
-- title:
--   Hs Virial: hard Sphere NBCVolume Flat eq
-- statement:
--   The Hs Virial construction uses the hard Sphere NBCVolume Flat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L128-L134
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L128-L134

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

theorem HsVirial.hardSphereNBCVolumeFlat_eq
    {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    hardSphereNBCVolumeFlat (k := k) (d := d) T =
    hardSphereNBCVolume (k := k) (d := d) T := by sorry
