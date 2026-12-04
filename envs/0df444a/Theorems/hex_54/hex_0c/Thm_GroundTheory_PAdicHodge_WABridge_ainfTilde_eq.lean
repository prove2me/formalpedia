-- Prove2me | Theorems.hex_54.hex_0c.Thm_GroundTheory_PAdicHodge_WABridge_ainfTilde_eq
-- name    : GroundTheory.PAdicHodge.WABridge.ainfTilde_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:51:59.277478+00:00
-- url     : https://prove2.me/theorems/540c0135-2b42-5439-8102-2ac1eb7ec1f0
-- title:
--   WABridge: ainf Tilde eq
-- statement:
--   The WABridge construction uses the ainf Tilde eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L71-L73

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WABridge.ainfTilde_eq (ρ : Set.Ioo (0 : ℝ) 1) (a : AInf ℂ_[p] p) :
    ainfTilde p a = (𝓣).ofRad ρ (awayToExt p ρ (algebraMap _ 𝔸 a)) := by sorry
