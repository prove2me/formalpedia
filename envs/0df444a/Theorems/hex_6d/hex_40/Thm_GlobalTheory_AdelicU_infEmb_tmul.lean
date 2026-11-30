-- Prove2me | Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
-- name    : GlobalTheory.AdelicU.infEmb_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:32:48.948398+00:00
-- url     : https://prove2.me/theorems/6d40b26f-b8c5-51b9-9089-36fdf53fb0ba
-- title:
--   Adelic U: inf Emb tmul
-- statement:
--   The Adelic U construction uses the inf Emb tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L213-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L213-L214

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
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (w : InfinitePlace F)
variable {F w}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.AdelicU.infEmb_tmul (τ : EmbOver E w) (a : w.Completion) (x : E) :
    infEmb τ (a ⊗ₜ[F] x) = InfinitePlace.Completion.extensionEmbedding w a * τ.1 x := by sorry

attribute [defeq] GlobalTheory.AdelicU.infEmb_tmul
