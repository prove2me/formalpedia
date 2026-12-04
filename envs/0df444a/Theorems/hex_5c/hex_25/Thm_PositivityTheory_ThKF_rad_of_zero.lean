-- Prove2me | Theorems.hex_5c.hex_25.Thm_PositivityTheory_ThKF_rad_of_zero
-- name    : PositivityTheory.ThKF.rad_of_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:56:28.538766+00:00
-- url     : https://prove2.me/theorems/5c258ec5-1721-5a72-9b3b-91ebad3d7681
-- title:
--   Th KF: rad of zero
-- statement:
--   The Th KF construction uses the rad of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L15-L28

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)

theorem PositivityTheory.ThKF.rad_of_zero (hs : ∀ x y, β x y = starRingEnd ℂ (β y x)) (hp : ∀ x, 0 ≤ (β x x).re) {x : Q} (h : β x x = 0) :
    β x = 0 := by sorry
