-- Prove2me | Theorems.hex_54.hex_f4.Thm_GroundTheory_PAdicHodge_WABridge_coe_iterate_rootRadius
-- name    : GroundTheory.PAdicHodge.WABridge.coe_iterate_rootRadius
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:02:24.947215+00:00
-- url     : https://prove2.me/theorems/54f4e6ac-380c-5312-90c3-2c36ad5771b3
-- title:
--   WABridge: coe iterate root Radius
-- statement:
--   The WABridge construction uses the coe iterate root Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L42-L47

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

theorem GroundTheory.PAdicHodge.WABridge.coe_iterate_rootRadius (τ : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (((frob ℂ_[p] p).rootRadius^[n] τ : Set.Ioo (0 : ℝ) 1) : ℝ) = (τ : ℝ) ^ ((p : ℝ)⁻¹ ^ n) := by sorry
