-- Prove2me | Theorems.hex_c8.hex_97.Thm_GroundTheory_PAdicHodge_WABridge_iotaPlus_pInv_mul
-- name    : GroundTheory.PAdicHodge.WABridge.iotaPlus_pInv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:41:50.732266+00:00
-- url     : https://prove2.me/theorems/c89779bf-96a8-568c-8396-73699bd2717a
-- title:
--   WABridge: iota Plus p Inv mul
-- statement:
--   The WABridge construction uses the iota Plus p Inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L38-L39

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

theorem GroundTheory.PAdicHodge.WABridge.iotaPlus_pInv_mul : iotaPlus ℂ_[p] p (pInv p) * (p : 𝔹) = 1 := by sorry
