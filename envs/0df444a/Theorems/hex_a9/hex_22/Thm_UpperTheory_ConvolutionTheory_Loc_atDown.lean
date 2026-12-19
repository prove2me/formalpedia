-- Prove2me | Theorems.hex_a9.hex_22.Thm_UpperTheory_ConvolutionTheory_Loc_atDown
-- name    : UpperTheory.ConvolutionTheory.Loc.atDown
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:58:44.959482+00:00
-- url     : https://prove2.me/theorems/a922388e-dba1-5aed-9ba1-ea7f001526d8
-- title:
--   Loc: at Down
-- statement:
--   The Loc construction uses the at Down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/AtDown.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/AtDown.lean#L7-L17

import Definitions.hex_89.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MatchOne
import Definitions.hex_86.hex_65.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_PlaceDown
import Definitions.hex_fd.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_AtDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Geo (mapGL incFin galFin)

theorem UpperTheory.ConvolutionTheory.Loc.atDown :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
      (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : PlacesOver E v), (∀ w' : PlacesOver E v, w' = w) → ∀ n : ℕ,
      ∃ ρ : ValueGroupWithZero (w.1.adicCompletion E), 0 < ρ ∧ ∀ φ ∈ SB (GL (Fin n) (w.1.adicCompletion E)), Function.support φ ⊆ ball n ρ →
        ∃ f ∈ SB (GL (Fin n) (v.adicCompletion F)), UpperTheory.ConvolutionTheory.GM.MatchAt σ v 1 (fun g => φ (UpperTheory.ConvolutionTheory.GM.cmp w g)) f := by sorry
