-- Prove2me | Theorems.hex_96.hex_81.Thm_GroundTheory_PAdicHodge_WABridge_iotaQ_algebraMap_acrisZero
-- name    : GroundTheory.PAdicHodge.WABridge.iotaQ_algebraMap_acrisZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:28.639706+00:00
-- url     : https://prove2.me/theorems/9681058f-f7ba-51f8-93ed-d4edcfe59d29
-- title:
--   WABridge: iota Q algebra Map acris Zero
-- statement:
--   The WABridge construction uses the iota Q algebra Map acris Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L234-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L234-L237

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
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
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.WABridge.iotaQ_algebraMap_acrisZero (n : ℕ) (y : ACrisZero ℂ_[p] p) :
    ACris.iotaQ ℂ_[p] p n (algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) y) =
      Ideal.Quotient.mk _ (y : 𝔸) := by sorry
