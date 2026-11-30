-- Prove2me | Theorems.hex_9b.hex_cc.Thm_GlobalTheory_LKMid_isTest_indicator
-- name    : GlobalTheory.LKMid.isTest_indicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:02.002132+00:00
-- url     : https://prove2.me/theorems/9bcc2abf-9759-5229-98ca-efca11ace0b1
-- title:
--   LKMid: is Test indicator
-- statement:
--   The LKMid construction uses the is Test indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRootSelectionUnitaryRankOne.lean#L283-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRootSelectionUnitaryRankOne.lean#L283-L296

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKMid.isTest_indicator {H : Type} [Group H] (θ : H →* H) (K : Subgroup H) (hK : K.map θ ≤ K) :
    IsTest θ K K (Set.indicator (K : Set H) 1) := by sorry
