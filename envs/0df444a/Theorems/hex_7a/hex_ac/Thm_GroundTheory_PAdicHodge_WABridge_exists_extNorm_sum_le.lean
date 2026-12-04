-- Prove2me | Theorems.hex_7a.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_exists_extNorm_sum_le
-- name    : GroundTheory.PAdicHodge.WABridge.exists_extNorm_sum_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:03:04.461252+00:00
-- url     : https://prove2.me/theorems/7aac47d2-2fbe-5ba9-92d1-7690360f4c03
-- title:
--   WABridge: exists ext Norm sum le
-- statement:
--   The WABridge construction uses the exists ext Norm sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean#L168-L179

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

theorem GroundTheory.PAdicHodge.WABridge.exists_extNorm_sum_le {σ : Set.Ioo (0 : ℝ) 1} (r : Set.Ioc (0 : ℝ) σ) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → (𝓣).RobbaExt σ) :
    ∃ j ∈ s, (𝓣).extNorm σ r (∑ k ∈ s, f k) ≤ (𝓣).extNorm σ r (f j) := by sorry
