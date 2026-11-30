-- Prove2me | Theorems.hex_a4.hex_67.Thm_HsVirial_hardSphere_nbc_volume_identity_flat
-- name    : HsVirial.hardSphere_nbc_volume_identity_flat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:38.633973+00:00
-- url     : https://prove2.me/theorems/a46715cc-8738-48fa-afa7-c17cf9ccbc9f
-- title:
--   Hs Virial: hard Sphere nbc volume identity flat
-- statement:
--   The NBC identity is unchanged when the configuration measure is written on
--   the flat Euclidean coordinate space.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L138-L156
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L138-L156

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

theorem HsVirial.hardSphere_nbc_volume_identity_flat
    {k d : Nat} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolumeFlat (k := k) (d := d) T := by sorry
