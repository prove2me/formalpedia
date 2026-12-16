-- Prove2me | Theorems.hex_bb.hex_ca.Thm_UpperTheory_cmField_real_tensor_bijective_cmType
-- name    : UpperTheory.cmField_real_tensor_bijective_cmType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:57.126857+00:00
-- url     : https://prove2.me/theorems/bbcaca99-f671-579f-9bbf-a96dec42ebee
-- title:
--   Upper Theory: cm Field real tensor bijective cm Type
-- statement:
--   The Upper Theory construction uses the cm Field real tensor bijective cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmFieldRealTensorBijectiveCmType.lean#L55-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmFieldRealTensorBijectiveCmType.lean#L55-L103

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
import Definitions.hex_9b.hex_86.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldRealTensorBijectiveCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed UpperTheory.Gal.W2.Seed.Ori
open scoped TensorProduct

theorem UpperTheory.cmField_real_tensor_bijective_cmType :
    TraceType → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Arith E), Function.Bijective (fun (z : ℝ ⊗[ℚ] E) (τ : Phi A) => ev1 τ.1 z) := by sorry
