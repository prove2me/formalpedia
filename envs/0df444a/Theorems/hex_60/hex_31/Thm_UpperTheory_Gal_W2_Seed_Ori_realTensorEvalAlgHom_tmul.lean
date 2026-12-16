-- Prove2me | Theorems.hex_60.hex_31.Thm_UpperTheory_Gal_W2_Seed_Ori_realTensorEvalAlgHom_tmul
-- name    : UpperTheory.Gal.W2.Seed.Ori.realTensorEvalAlgHom_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:30:04.572174+00:00
-- url     : https://prove2.me/theorems/6031639a-640a-5973-8f99-b3943e844ea2
-- title:
--   Ori: real Tensor Eval Alg Hom tmul
-- statement:
--   The Ori construction uses the real Tensor Eval Alg Hom tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/OrientEv.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/OrientEv.lean#L20-L21

import Mathlib
import Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_CodiffUnit
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Seed UpperTheory.Gal.W2.Seed.Ori
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.Gal.W2.Seed.Ori.realTensorEvalAlgHom_tmul (σ : E →+* ℂ) (r : ℝ) (x : E) : ev1 σ (r ⊗ₜ x) = r • σ x := by sorry
