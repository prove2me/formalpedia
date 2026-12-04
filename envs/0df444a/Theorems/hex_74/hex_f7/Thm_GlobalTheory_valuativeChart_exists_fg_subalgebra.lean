-- Prove2me | Theorems.hex_74.hex_f7.Thm_GlobalTheory_valuativeChart_exists_fg_subalgebra
-- name    : GlobalTheory.valuativeChart_exists_fg_subalgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:55:37.211855+00:00
-- url     : https://prove2.me/theorems/74f72ace-b2e8-5233-a230-229f2c5af47c
-- title:
--   Global Theory: valuative Chart exists fg subalgebra
-- statement:
--   The Global Theory construction uses the valuative Chart exists fg subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteTypeValuationCenter.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteTypeValuationCenter.lean#L9-L21

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeSubalgebraValuationLeOne
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeValuationCenter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory

theorem GlobalTheory.valuativeChart_exists_fg_subalgebra :
    ∀ (A B k : Type) [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
      [Algebra.EssFiniteType A B] [Field k] (φ : B →+* k) (V : ValuationSubring k),
      RingHom.ker φ = maximalIdeal B → (∀ a : A, V.valuation (φ (algebraMap A B a)) ≤ 1) →
      ∃ C : Subalgebra A B, Algebra.FiniteType A C ∧ (∀ c ∈ C, V.valuation (φ c) ≤ 1) ∧
        ∀ b : B, ∃ a ∈ C, ∃ s ∈ C, IsUnit s ∧ s * b = a := by sorry
