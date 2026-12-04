-- Prove2me | Theorems.hex_74.hex_73.Thm_PositivityTheory_ThKF_mkR_eq_zero
-- name    : PositivityTheory.ThKF.mkR_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:46:08.424218+00:00
-- url     : https://prove2.me/theorems/747383db-e3b0-5931-a9ea-f92473054732
-- title:
--   Th KF: mk R eq zero
-- statement:
--   The Th KF construction uses the mk R eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L39-L39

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

theorem PositivityTheory.ThKF.mkR_eq_zero {x : Q} : mkR β x = 0 ↔ β x = 0 := by sorry
