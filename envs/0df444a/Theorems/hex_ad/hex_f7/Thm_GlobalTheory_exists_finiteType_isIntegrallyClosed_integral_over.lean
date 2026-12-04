-- Prove2me | Theorems.hex_ad.hex_f7.Thm_GlobalTheory_exists_finiteType_isIntegrallyClosed_integral_over
-- name    : GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:19.883766+00:00
-- url     : https://prove2.me/theorems/adf7a166-52ae-586b-abee-21fc2d3a3f3e
-- title:
--   Global Theory: exists finite Type is Integrally Closed integral over
-- statement:
--   The Global Theory construction uses the exists finite Type is Integrally Closed integral over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOver.lean#L35-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOver.lean#L35-L84

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_14.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOver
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

theorem GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over :
    ∀ (A B : Type) [CommRing A] [Algebra.EssFiniteType ℤ A] [CommRing B] [IsDomain B]
      [IsIntegrallyClosed B] [Algebra A B] (C : Subalgebra A B), Algebra.FiniteType A C →
      (∀ b : B, ∃ a ∈ C, ∃ s ∈ C, s ≠ 0 ∧ s * b = a) →
      ∃ C' : Subalgebra A B, C ≤ C' ∧ Algebra.FiniteType A C' ∧ IsIntegrallyClosed C' ∧
        ∀ x ∈ C', IsIntegral C x := by sorry
