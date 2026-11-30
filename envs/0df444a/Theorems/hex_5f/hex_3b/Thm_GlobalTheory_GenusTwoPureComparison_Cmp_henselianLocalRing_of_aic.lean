-- Prove2me | Theorems.hex_5f.hex_3b.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_henselianLocalRing_of_aic
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.henselianLocalRing_of_aic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:16:36.484338+00:00
-- url     : https://prove2.me/theorems/5f3bd86a-f674-5f29-816e-c42f8d52ce51
-- title:
--   Cmp: henselian Local Ring of aic
-- statement:
--   The Cmp construction uses the henselian Local Ring of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L31-L46

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC

theorem GlobalTheory.GenusTwoPureComparison.Cmp.henselianLocalRing_of_aic {T : Type} [CommRing T] [IsLocalRing T] (hT : AIC T) : HenselianLocalRing T := by sorry
