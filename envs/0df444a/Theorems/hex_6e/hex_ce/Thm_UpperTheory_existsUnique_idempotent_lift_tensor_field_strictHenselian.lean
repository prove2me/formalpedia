-- Prove2me | Theorems.hex_6e.hex_ce.Thm_UpperTheory_existsUnique_idempotent_lift_tensor_field_strictHenselian
-- name    : UpperTheory.existsUnique_idempotent_lift_tensor_field_strictHenselian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:47.460573+00:00
-- url     : https://prove2.me/theorems/6ece42e4-3060-55d1-8498-959fa5288294
-- title:
--   Upper Theory: exists Unique idempotent lift tensor field strict Henselian
-- statement:
--   The Upper Theory construction uses the exists Unique idempotent lift tensor field strict Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsUniqueIdempotentLiftTensorFieldStrictHense.lean#L90-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsUniqueIdempotentLiftTensorFieldStrictHense.lean#L90-L148

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_8f.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueIdempotentLiftTensorFieldStrictHense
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

theorem UpperTheory.existsUnique_idempotent_lift_tensor_field_strictHenselian :
    ∀ (O R K : Type) [CommRing O] [CommRing R] [Field K] [Algebra O R] [Algebra O K] [Algebra.IsIntegral O R] [Algebra.IsIntegral O K], SH O → ∀ e' : R ⊗[O] K, IsIdempotentElem e' → ∃! e : R, IsIdempotentElem e ∧ (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] K) e = e' := by sorry
