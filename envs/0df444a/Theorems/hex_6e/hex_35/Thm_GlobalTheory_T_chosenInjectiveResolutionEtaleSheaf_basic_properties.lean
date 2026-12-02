-- Prove2me | Theorems.hex_6e.hex_35.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_basic_properties
-- name    : GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_basic_properties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:36:24.595625+00:00
-- url     : https://prove2.me/theorems/6e354f07-123e-590e-8d3d-3a49663dc69b
-- title:
--   T: chosen Injective Resolution Etale Sheaf basic properties
-- statement:
--   The T construction uses the chosen Injective Resolution Etale Sheaf basic properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_basic_properties : ∀ (R : Type) [CommRing R] (F : Shv R), (∀ n : ℤ, Injective ((res R F).X n)) ∧ (∀ n : ℤ, n < 0 → IsZero ((res R F).X n)) ∧ Mono (resι R F) ∧ (∃ w : resι R F ≫ (res R F).d 0 1 = 0, (ShortComplex.mk _ _ w).Exact) ∧ (∀ n : ℤ, n ≠ 0 → (res R F).ExactAt n) ∧ ∀ (E : Spc) (n : ℤ), 0 < n → IsZero (((chains R).obj E).X n) := by sorry
