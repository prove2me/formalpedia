-- Prove2me | Theorems.hex_80.hex_0e.Thm_GlobalTheory_AdelicU_absBar_le_one_of_monic
-- name    : GlobalTheory.AdelicU.absBar_le_one_of_monic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:10.310153+00:00
-- url     : https://prove2.me/theorems/800e59c7-d249-53d8-a72a-c2a2697ab273
-- title:
--   Adelic U: abs Bar le one of monic
-- statement:
--   The Adelic U construction uses the abs Bar le one of monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L86-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L86-L111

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
variable (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.AdelicU.absBar_le_one_of_monic {x : FvBar F v} (p : Polynomial ℤ) (hp : p.Monic)
    (hx : p.eval₂ (Int.castRingHom _) x = 0) : absBar F v x ≤ 1 := by sorry
