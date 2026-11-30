-- Prove2me | Theorems.hex_a0.hex_04.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_isAlgClosed_residueField_of_aic
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.isAlgClosed_residueField_of_aic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:16:26.847678+00:00
-- url     : https://prove2.me/theorems/a004bc3c-f8bb-5439-ad2c-29f829222f34
-- title:
--   Cmp: is Alg Closed residue Field of aic
-- statement:
--   The Cmp construction uses the is Alg Closed residue Field of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L48-L57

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

theorem GlobalTheory.GenusTwoPureComparison.Cmp.isAlgClosed_residueField_of_aic {T : Type} [CommRing T] [IsLocalRing T] (hT : AIC T) :
    IsAlgClosed (IsLocalRing.ResidueField T) := by sorry
