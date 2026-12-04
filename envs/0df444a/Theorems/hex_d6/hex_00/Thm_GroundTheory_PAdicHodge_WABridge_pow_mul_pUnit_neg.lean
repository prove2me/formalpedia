-- Prove2me | Theorems.hex_d6.hex_00.Thm_GroundTheory_PAdicHodge_WABridge_pow_mul_pUnit_neg
-- name    : GroundTheory.PAdicHodge.WABridge.pow_mul_pUnit_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:53.963201+00:00
-- url     : https://prove2.me/theorems/d60078b5-9ea3-5330-8493-646b969d1b09
-- title:
--   WABridge: pow mul p Unit neg
-- statement:
--   The WABridge construction uses the pow mul p Unit neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L63-L67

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

theorem GroundTheory.PAdicHodge.WABridge.pow_mul_pUnit_neg (j : ℕ) :
    (p : 𝔸) ^ j * ((pUnit p ^ (-(j : ℤ)) : 𝔸ˣ) : 𝔸) = 1 := by sorry
