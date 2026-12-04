-- Prove2me | Theorems.hex_88.hex_b5.Thm_GroundTheory_PAdicHodge_WABridge_tildeFrobSymm_mem_range
-- name    : GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:50:37.973491+00:00
-- url     : https://prove2.me/theorems/88b5a52a-a959-59d7-86d2-910ee8244a79
-- title:
--   WABridge: tilde Frob Symm mem range
-- statement:
--   The WABridge construction uses the tilde Frob Symm mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L31-L35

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

theorem GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_range {τ : Set.Ioo (0 : ℝ) 1} {x : (𝓣).RobbaTilde}
    (hx : x ∈ ((𝓣).ofRad τ).range) :
    (frob ℂ_[p] p).tildeFrobSymm x ∈ ((𝓣).ofRad ((frob ℂ_[p] p).rootRadius τ)).range := by sorry
