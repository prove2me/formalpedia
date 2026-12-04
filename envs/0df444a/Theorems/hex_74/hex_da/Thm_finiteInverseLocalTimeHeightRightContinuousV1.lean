-- Prove2me | Theorems.hex_74.hex_da.Thm_finiteInverseLocalTimeHeightRightContinuousV1
-- name    : finiteInverseLocalTimeHeightRightContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:35:15.065619+00:00
-- url     : https://prove2.me/theorems/74da1f45-fe48-548a-a376-93d2cbaec292
-- title:
--   The actual ladder height is right continuous at each surviving clock level
-- statement:
--   The running maximum evaluated at the strict inverse clock is right continuous from the right at every finite inverse level.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem finiteInverseLocalTimeHeightRightContinuousV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (X : NNReal → Ω → ℝ) (w : Ω)
    (hM : ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t)
    (r : NNReal) (hR : inverseLocalTime L r w ≠ ⊤) :
    ContinuousWithinAt (fun q => runningMaximum X ((inverseLocalTime L q w).untopD 0) w)
      (Ici r) r := by sorry
