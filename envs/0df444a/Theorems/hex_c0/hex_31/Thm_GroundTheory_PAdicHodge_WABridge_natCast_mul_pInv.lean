-- Prove2me | Theorems.hex_c0.hex_31.Thm_GroundTheory_PAdicHodge_WABridge_natCast_mul_pInv
-- name    : GroundTheory.PAdicHodge.WABridge.natCast_mul_pInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:17.744817+00:00
-- url     : https://prove2.me/theorems/c0316db8-d689-501f-8376-d85bca49037b
-- title:
--   WABridge: nat Cast mul p Inv
-- statement:
--   The WABridge construction uses the nat Cast mul p Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean#L34-L36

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

theorem GroundTheory.PAdicHodge.WABridge.natCast_mul_pInv : (p : BCrisPlus ℂ_[p] p) * pInv p = 1 := by sorry
