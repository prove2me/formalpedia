-- Prove2me | Theorems.hex_4a.hex_59.Thm_GroundTheory_PAdicHodge_WABridge_radTwo_lt_radC
-- name    : GroundTheory.PAdicHodge.WABridge.radTwo_lt_radC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:15:04.447477+00:00
-- url     : https://prove2.me/theorems/4a59a91b-767e-5f8a-a61b-98b2672331d9
-- title:
--   WABridge: rad Two lt rad C
-- statement:
--   The WABridge construction uses the rad Two lt rad C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L41-L41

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

theorem GroundTheory.PAdicHodge.WABridge.radTwo_lt_radC : (radTwo p : ℝ) < radC p := by sorry
