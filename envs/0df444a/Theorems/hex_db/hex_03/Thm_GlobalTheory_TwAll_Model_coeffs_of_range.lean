-- Prove2me | Theorems.hex_db.hex_03.Thm_GlobalTheory_TwAll_Model_coeffs_of_range
-- name    : GlobalTheory.TwAll.Model.coeffs_of_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:10:11.227224+00:00
-- url     : https://prove2.me/theorems/db0339cd-83ff-54bd-ac1f-cf1a3eb7cf3e
-- title:
--   Model: coeffs of range
-- statement:
--   The Model construction uses the coeffs of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L142-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L142-L171

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X}
variable (T : NTh D.R D.host D.what₂ D.LL0 N X Y)

theorem GlobalTheory.TwAll.Model.coeffs_of_range {O V Δ : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommMonoid Δ]
    (S : Submodule O V) (t : S ⊗[O] AddMonoidAlgebra O Δ) :
    ∃ Xi : Δ →₀ V, S.subtype.rTensor _ t = Xi.sum (fun δ f => f ⊗ₜ[O] AddMonoidAlgebra.single δ (1 : O)) ∧
      ∀ δ, Xi δ ∈ S := by sorry
