-- Prove2me | Theorems.hex_d4.hex_3e.Thm_GroundTheory_PAdicHodge_WABridge_coe_powRadius
-- name    : GroundTheory.PAdicHodge.WABridge.coe_powRadius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:44:16.048398+00:00
-- url     : https://prove2.me/theorems/d43e905d-fc8e-5f7f-a490-30c5c629ba1a
-- title:
--   WABridge: coe pow Radius
-- statement:
--   The WABridge construction uses the coe pow Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L144-L147

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WABridge.coe_powRadius (σ : Set.Ioo (0 : ℝ) 1) :
    (((frob ℂ_[p] p).powRadius σ : Set.Ioo (0 : ℝ) 1) : ℝ) = (σ : ℝ) ^ p := by sorry
