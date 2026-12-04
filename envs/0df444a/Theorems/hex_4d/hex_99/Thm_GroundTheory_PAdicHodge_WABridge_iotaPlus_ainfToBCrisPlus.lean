-- Prove2me | Theorems.hex_4d.hex_99.Thm_GroundTheory_PAdicHodge_WABridge_iotaPlus_ainfToBCrisPlus
-- name    : GroundTheory.PAdicHodge.WABridge.iotaPlus_ainfToBCrisPlus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:04.063411+00:00
-- url     : https://prove2.me/theorems/4d994d34-c536-51e7-a44a-924590a7bc49
-- title:
--   WABridge: iota Plus ainf To BCris Plus
-- statement:
--   The WABridge construction uses the iota Plus ainf To BCris Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L24-L28

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WABridge.iotaPlus_ainfToBCrisPlus (a : AInf ℂ_[p] p) :
    iotaPlus ℂ_[p] p (ainfToBCrisPlus p a) =
      toBDeRhamPlus (normInteger ℂ_[p]) p (algebraMap _ 𝔸 a) := by sorry
