-- Prove2me | Theorems.hex_6d.hex_05.Thm_GlobalTheory_AdelicU_htOf_inv
-- name    : GlobalTheory.AdelicU.htOf_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:33:14.538786+00:00
-- url     : https://prove2.me/theorems/6d056c7b-41dd-5587-b54a-29f32f946c4c
-- title:
--   Adelic U: ht Of inv
-- statement:
--   The Adelic U construction uses the ht Of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L27-L29

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.AdelicU.htOf_inv (N : Matrix n n A → ℝ≥0) (g : GL n A) : htOf N g⁻¹ = htOf N g := by sorry
