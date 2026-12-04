-- Prove2me | Theorems.hex_d3.hex_88.Thm_GroundTheory_PAdicHodge_WABridge_extNorm_awayToExt
-- name    : GroundTheory.PAdicHodge.WABridge.extNorm_awayToExt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:43:10.659306+00:00
-- url     : https://prove2.me/theorems/d388bbc2-64de-515d-b1aa-dd70fc160374
-- title:
--   WABridge: ext Norm away To Ext
-- statement:
--   The WABridge construction uses the ext Norm away To Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L163-L166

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

theorem GroundTheory.PAdicHodge.WABridge.extNorm_awayToExt (ρ : Set.Ioo (0 : ℝ) 1) (r : Set.Ioc (0 : ℝ) ρ) (a : 𝔸) :
    (𝓣).extNorm ρ r (awayToExt p ρ a) = gn ℂ_[p] p r a := by sorry
