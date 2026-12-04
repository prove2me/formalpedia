-- Prove2me | Theorems.hex_81.hex_d8.Thm_GroundTheory_PAdicHodge_WABridge_lt_rootRadius
-- name    : GroundTheory.PAdicHodge.WABridge.lt_rootRadius
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:15:23.427768+00:00
-- url     : https://prove2.me/theorems/81d807a9-7f70-56d7-92a0-0090c2a04206
-- title:
--   WABridge: lt root Radius
-- statement:
--   The WABridge construction uses the lt root Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L18-L21

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WABridge.lt_rootRadius (τ : Set.Ioo (0 : ℝ) 1) : (τ : ℝ) < (frob ℂ_[p] p).rootRadius τ := by sorry
