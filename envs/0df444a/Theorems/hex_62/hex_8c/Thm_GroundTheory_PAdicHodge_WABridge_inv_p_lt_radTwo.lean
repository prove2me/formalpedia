-- Prove2me | Theorems.hex_62.hex_8c.Thm_GroundTheory_PAdicHodge_WABridge_inv_p_lt_radTwo
-- name    : GroundTheory.PAdicHodge.WABridge.inv_p_lt_radTwo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:15:04.91491+00:00
-- url     : https://prove2.me/theorems/628c4206-e6bb-5893-ad9f-707b67a58581
-- title:
--   WABridge: inv p lt rad Two
-- statement:
--   The WABridge construction uses the inv p lt rad Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L31-L32

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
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

theorem GroundTheory.PAdicHodge.WABridge.inv_p_lt_radTwo : (p : ℝ)⁻¹ < radTwo p := by sorry
