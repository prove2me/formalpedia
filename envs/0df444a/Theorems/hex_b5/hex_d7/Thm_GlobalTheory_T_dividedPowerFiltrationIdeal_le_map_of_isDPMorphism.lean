-- Prove2me | Theorems.hex_b5.hex_d7.Thm_GlobalTheory_T_dividedPowerFiltrationIdeal_le_map_of_isDPMorphism
-- name    : GlobalTheory.T.dividedPowerFiltrationIdeal_le_map_of_isDPMorphism
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:51.747194+00:00
-- url     : https://prove2.me/theorems/b5d71e5f-3311-5634-b6ed-7d4dd9bf5ee9
-- title:
--   T: divided Power Filtration Ideal le map of is DPMorphism
-- statement:
--   The T construction uses the divided Power Filtration Ideal le map of is DPMorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltrationIdealLeMapOfIsDPMorphismStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltrationIdealLeMapOfIsDPMorphismStatement.lean#L7-L8

import Mathlib
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphism
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ef.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dividedPowerFiltrationIdeal_le_map_of_isDPMorphism : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (C : Type) [CommRing C] (J' : Ideal C) (δ' : DividedPowers J') (f : B →+* C), IsDPMorphism δ δ' f → J' = J.map f → ∀ N, fil δ' N ≤ (fil δ N).map f := by sorry
