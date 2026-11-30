-- Prove2me | Theorems.hex_67.hex_8f.Thm_UpperTheory_ConvolutionTheory_Loc_normInj
-- name    : UpperTheory.ConvolutionTheory.Loc.normInj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:13:16.795133+00:00
-- url     : https://prove2.me/theorems/678fd4ac-a422-5c9c-9adf-35f5daf2f826
-- title:
--   Loc: norm Inj
-- statement:
--   The Loc construction uses the norm Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/NormInj.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/NormInj.lean#L20-L32

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.normInj :
    ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E),
      (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ (n : ℕ) (γ : GL (Fin n) k), IsRegSemisimple γ → ∀ δ δ' : GL (Fin n) E,
        IsNormOf σ δ γ → IsNormOf σ δ' γ → TwConjugate (sigmaGL σ) δ δ' := by sorry
