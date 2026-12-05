-- Prove2me | Theorems.hex_9e.hex_bc.Thm_GroundTheory_PAdicHodge_WABridge_mem_allRad_of_tildeFrob_eq
-- name    : GroundTheory.PAdicHodge.WABridge.mem_allRad_of_tildeFrob_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:44:17.711888+00:00
-- url     : https://prove2.me/theorems/9ebc55a9-6541-5f67-a3e5-6a06ba84782e
-- title:
--   WABridge: mem all Rad of tilde Frob eq
-- statement:
--   The WABridge construction uses the mem all Rad of tilde Frob eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L78-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L78-L113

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

theorem GroundTheory.PAdicHodge.WABridge.mem_allRad_of_tildeFrob_eq {m : ℕ} (C : Matrix (Fin m) (Fin m) (𝓣).RobbaTilde)
    (hC : ∀ i j, C i j ∈ allRad p) (y : Fin m → (𝓣).RobbaTilde)
    (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) = ∑ j, C i j * y j) (i : Fin m) :
    y i ∈ allRad p := by sorry
