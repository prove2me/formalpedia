-- Prove2me | Theorems.hex_bf.hex_04.Thm_GroundTheory_Arith_Abelian_X_sub_X_mul_divDiff
-- name    : GroundTheory.Arith.Abelian.X_sub_X_mul_divDiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:49:40.957619+00:00
-- url     : https://prove2.me/theorems/bf04bd89-d7ad-5ce6-bb75-c529ea71044f
-- title:
--   Abelian: X sub X mul div Diff
-- statement:
--   The Abelian construction uses the X sub X mul div Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L115-L129

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.X_sub_X_mul_divDiff (f : PowerSeries R) :
    (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff f =
      PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) f -
        PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) f := by sorry
