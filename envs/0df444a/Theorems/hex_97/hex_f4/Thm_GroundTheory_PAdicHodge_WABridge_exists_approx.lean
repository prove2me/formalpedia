-- Prove2me | Theorems.hex_97.hex_f4.Thm_GroundTheory_PAdicHodge_WABridge_exists_approx
-- name    : GroundTheory.PAdicHodge.WABridge.exists_approx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:15:53.331675+00:00
-- url     : https://prove2.me/theorems/97f41500-b182-5913-812b-2eaf63ebf949
-- title:
--   WABridge: exists approx
-- statement:
--   The WABridge construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L53-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean#L53-L203

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d7.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_e9.hex_77.Thm_GroundTheory_PAdicHodge_WittTilt_exists_approx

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

theorem GroundTheory.PAdicHodge.WABridge.exists_approx {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) {M : ℝ} (hM : 1 ≤ M)
    (hdec : ∀ k : ℕ, tn hx ((frob ℂ_[p] p).rootRadius^[k] (radC p)) ^ (p ^ k) ≤
      (radC p : ℝ) ^ k * M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : 𝔸, (∀ r : Set.Ioc (0 : ℝ) (radTwo p), radA p ≤ r →
        (𝓣).extNorm (radTwo p) r (rep hx (radTwo p) - awayToExt p (radTwo p) s) ≤ ε) ∧
      gn ℂ_[p] p (radA p) s ≤ max (tn hx ⟨radA p, radA_pos, radA_lt_one⟩) 1 := by sorry
