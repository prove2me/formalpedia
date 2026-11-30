-- Prove2me | Theorems.hex_50.hex_2c.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_monic_eq_prod_of_aic
-- name    : GlobalTheory.GenusTwoPureComparison.Cmp.monic_eq_prod_of_aic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:16:25.706296+00:00
-- url     : https://prove2.me/theorems/502ccb53-dd24-5dd3-b74b-c40e0771f937
-- title:
--   Cmp: monic eq prod of aic
-- statement:
--   The Cmp construction uses the monic eq prod of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueFieldOfAic.lean#L10-L29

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

theorem GlobalTheory.GenusTwoPureComparison.Cmp.monic_eq_prod_of_aic {T : Type} [CommRing T] (hT : AIC T) :
    ∀ (n : ℕ) (f : T[X]), f.Monic → f.natDegree = n → ∃ s : Multiset T, f = (s.map fun a => X - C a).prod := by sorry
