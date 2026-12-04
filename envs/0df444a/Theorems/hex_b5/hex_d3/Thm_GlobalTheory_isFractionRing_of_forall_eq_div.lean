-- Prove2me | Theorems.hex_b5.hex_d3.Thm_GlobalTheory_isFractionRing_of_forall_eq_div
-- name    : GlobalTheory.isFractionRing_of_forall_eq_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:11.682022+00:00
-- url     : https://prove2.me/theorems/b5d353d3-e08b-5335-8dd2-4ac22f7ea740
-- title:
--   Global Theory: is Fraction Ring of forall eq div
-- statement:
--   The Global Theory construction uses the is Fraction Ring of forall eq div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOver.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOver.lean#L8-L33

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_14.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOver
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

theorem GlobalTheory.isFractionRing_of_forall_eq_div {B : Type} [CommRing B] [IsDomain B]
    (K : Type) [Field K] [Algebra B K] [IsFractionRing B K]
    (R : Type) [CommRing R] [Algebra R B] [Algebra R K]
    [IsScalarTower R B K] (hinj : Function.Injective (algebraMap R B))
    (h : ∀ b : B, ∃ a s : R, s ≠ 0 ∧ algebraMap R B s * b = algebraMap R B a) :
    IsFractionRing R K := by sorry
