-- Prove2me | Theorems.hex_da.hex_76.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_glue_of_int
-- name    : GlobalTheory.TwU.IntegralHilbert90Unramified.exists_glue_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:18.950943+00:00
-- url     : https://prove2.me/theorems/da76fb67-be38-5de5-a5da-fdf4ce90da20
-- title:
--   Integral Hilbert90 Unramified: exists glue of int
-- statement:
--   The Integral Hilbert90 Unramified construction uses the exists glue of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L83-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralHilbert90FiniteIdelesTrivialWhereTrivial.lean#L83-L113

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90Unramified
open GlobalTheory.AdeleBaseChange GlobalTheory.TwU.IntegralHilbert90

theorem GlobalTheory.TwU.IntegralHilbert90Unramified.exists_glue_of_int {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (f : HeightOneSpectrum (𝓞 F) → 𝓞 E) : ∃ a : AfE F E,
    ∀ (g : E →ₐ[F] E) (ι : AfE F E →+* FiniteAdeleRing (𝓞 E) E),
      (∀ x b, ι (x ⊗ₜ[F] b) = algebraMap E _ x * adMap F E b) →
      ∀ P : HeightOneSpectrum (𝓞 E), ι (sigR g _ a) P =
        algebraMap E _ (g (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))) := by sorry
