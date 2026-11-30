-- Prove2me | Theorems.hex_5b.hex_b1.Thm_GlobalTheory_HeckeUnif_unifIdele_exists_chiAt
-- name    : GlobalTheory.HeckeUnif.unifIdele_exists_chiAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:44:59.593047+00:00
-- url     : https://prove2.me/theorems/5bb1d2bf-6028-5f44-867d-e80806185ff6
-- title:
--   Hecke Unif: unif Idele exists chi At
-- statement:
--   The Hecke Unif construction uses the unif Idele exists chi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CmLocalCharacterValueBounded.lean#L29-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CmLocalCharacterValueBounded.lean#L29-L115

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_6a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmExtensionAdelesStandardModelDictionaryStatement
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMFieldStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeIdempotentEqIndicatorPrimeStatement
import Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmLocalCharacterValueBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
open GlobalTheory GlobalTheory.HeckeUnif

theorem GlobalTheory.HeckeUnif.unifIdele_exists_chiAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (χ : (AE F E)ˣ →* Circle) (P : HeightOneSpectrum (𝓞 E)), (∃ x, IsUnifIdele σ P x) ∧ (IsUnramAt σ χ P → ∀ x, IsUnifIdele σ P x → chiAt σ χ P = (χ x : ℂ)) ∧ ‖chiAt σ χ P‖ ≤ 1 := by sorry
