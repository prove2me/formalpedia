-- Prove2me | Theorems.hex_93.hex_97.Thm_GroundTheory_Arith_Abelian_constantCoeff_wAt
-- name    : GroundTheory.Arith.Abelian.constantCoeff_wAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:06.915936+00:00
-- url     : https://prove2.me/theorems/9397dd0b-c4cd-5599-b077-28a71487c7cd
-- title:
--   Abelian: constant Coeff w At
-- statement:
--   The Abelian construction uses the constant Coeff w At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L195-L197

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

theorem GroundTheory.Arith.Abelian.constantCoeff_wAt {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) : MvPowerSeries.constantCoeff (wAt W u) = 0 := by sorry
