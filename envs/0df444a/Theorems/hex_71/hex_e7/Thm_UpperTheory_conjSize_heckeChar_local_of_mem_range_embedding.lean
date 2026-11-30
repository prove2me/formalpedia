-- Prove2me | Theorems.hex_71.hex_e7.Thm_UpperTheory_conjSize_heckeChar_local_of_mem_range_embedding
-- name    : UpperTheory.conjSize_heckeChar_local_of_mem_range_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:48:01.038039+00:00
-- url     : https://prove2.me/theorems/71e7f23e-a58f-5dee-ad46-a4a1619ba3f1
-- title:
--   Upper Theory: conj Size hecke Char local of mem range embedding
-- statement:
--   The Upper Theory construction uses the conj Size hecke Char local of mem range embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConjSizeHeckeCharLocalOfMemRangeEmbedding.lean#L147-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConjSizeHeckeCharLocalOfMemRangeEmbedding.lean#L147-L164

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_0a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnitsStatement
import Definitions.hex_7c.hex_f6.Def_Development_AutomorphicArithmetic_DivisorFrames_ConjSizeHeckeCharLocalOfMemRangeEmbedding
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.ConjSize

theorem UpperTheory.conjSize_heckeChar_local_of_mem_range_embedding :
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (χ : Formalism.L2.Host.HChar L) {I : Type} [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ), χ.HasInf φ n → ∀ {K : Type} [Field K] [NumberField K] (ι τ : K →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (x : (w.adicCompletion L)ˣ), ((χ.loc w x : ℂˣ) : ℂ) ∈ Set.range ι → GlobalTheory.ConjSize.Un ι τ ((χ.loc w x : ℂˣ) : ℂ) := by sorry
