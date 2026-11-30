-- Prove2me | Theorems.hex_4a.hex_24.Thm_UpperTheory_ConvolutionTheory_Loc_orbProper
-- name    : UpperTheory.ConvolutionTheory.Loc.orbProper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:12:52.613454+00:00
-- url     : https://prove2.me/theorems/4a243f73-e9be-5d2a-9965-57fa48cc5c5d
-- title:
--   Loc: orb Proper
-- statement:
--   The Loc construction uses the orb Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/OrbProper.lean#L82-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/OrbProper.lean#L82-L110

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_ff.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ExtCont
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.orbProper :
    ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
        [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E], ∀ σ : E ≃ₐ[k] E, (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) →
      ∀ (n : ℕ) (δ : GL (Fin n) E), IsTwRegSemisimple σ δ → ∀ C : Set (GL (Fin n) E), IsCompact C →
        ∃ D : Set (GL (Fin n) E), IsCompact D ∧ ∀ x, twConj (sigmaGL σ) x δ ∈ C → ∃ t ∈ twCent (sigmaGL σ) δ, ∃ d ∈ D, x = t * d := by sorry
