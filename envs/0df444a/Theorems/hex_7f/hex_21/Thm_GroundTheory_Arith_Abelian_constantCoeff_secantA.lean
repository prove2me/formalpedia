-- Prove2me | Theorems.hex_7f.hex_21.Thm_GroundTheory_Arith_Abelian_constantCoeff_secantA
-- name    : GroundTheory.Arith.Abelian.constantCoeff_secantA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:42.232463+00:00
-- url     : https://prove2.me/theorems/7f213c95-82de-5878-89d9-6d51410f3f74
-- title:
--   Abelian: constant Coeff secant A
-- statement:
--   The Abelian construction uses the constant Coeff secant A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L237-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L237-L240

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

theorem GroundTheory.Arith.Abelian.constantCoeff_secantA :
    MvPowerSeries.constantCoeff (secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W))
      = 0 := by sorry
