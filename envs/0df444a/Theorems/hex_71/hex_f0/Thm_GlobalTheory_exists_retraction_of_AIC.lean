-- Prove2me | Theorems.hex_71.hex_f0.Thm_GlobalTheory_exists_retraction_of_AIC
-- name    : GlobalTheory.exists_retraction_of_AIC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:38.153552+00:00
-- url     : https://prove2.me/theorems/71f014fa-3300-55f4-a7ed-c270cd8af931
-- title:
--   Global Theory: exists retraction of AIC
-- statement:
--   The Global Theory construction uses the exists retraction of AIC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRoots.lean#L44-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRoots.lean#L44-L92

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_retraction_of_AIC : ∀ (D T E : Type) [CommRing D] [IsDomain D] [CommRing T] [IsDomain T]
    [Algebra D T] [Algebra.IsIntegral D T] [CommRing E] [Algebra D E] [Algebra.IsIntegral D E],
    AIC T → ∀ (ι : T →ₐ[D] E) (Q : Ideal E), Q.IsPrime → Q.comap (algebraMap D E) = ⊥ →
    ∃ χ : E →ₐ[D] T, χ.comp ι = AlgHom.id D T ∧ RingHom.ker χ = Q := by sorry
