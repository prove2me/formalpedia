-- Prove2me | Theorems.hex_a6.hex_08.Thm_GroundTheory_PAdicHodge_WABridge_pow_mul_mem_acrisZero
-- name    : GroundTheory.PAdicHodge.WABridge.pow_mul_mem_acrisZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:14:59.539889+00:00
-- url     : https://prove2.me/theorems/a608b42e-9abc-56d8-9c3a-f459965117be
-- title:
--   WABridge: pow mul mem acris Zero
-- statement:
--   The WABridge construction uses the pow mul mem acris Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L69-L73

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WABridge.pow_mul_mem_acrisZero {z : 𝔸} {j : ℕ}
    (hz : gn ℂ_[p] p (radA p) z ≤ radA p ^ (-(j : ℤ))) : (p : 𝔸) ^ j * z ∈ ACrisZero ℂ_[p] p := by sorry
