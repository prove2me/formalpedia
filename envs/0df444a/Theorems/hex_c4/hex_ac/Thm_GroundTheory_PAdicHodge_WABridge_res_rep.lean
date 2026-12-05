-- Prove2me | Theorems.hex_c4.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_res_rep
-- name    : GroundTheory.PAdicHodge.WABridge.res_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:50:07.358477+00:00
-- url     : https://prove2.me/theorems/c4ac20e6-e824-5d15-9a1b-e41e4b06002b
-- title:
--   WABridge: res rep
-- statement:
--   The WABridge construction uses the res rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L126-L128

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res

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

theorem GroundTheory.PAdicHodge.WABridge.res_rep {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) {ρ0 ρ1 : Set.Ioo (0 : ℝ) 1}
    (h : (ρ1 : ℝ) ≤ ρ0) : (𝓣).res h (rep hx ρ0) = rep hx ρ1 := by sorry
