-- Prove2me | Theorems.hex_87.hex_68.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_pow_mem_ball
-- name    : UpperTheory.ConvolutionTheory.Loc.BallG.pow_mem_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:46:37.963316+00:00
-- url     : https://prove2.me/theorems/8768f392-d3b0-4fc9-b50d-7eb75534fbac
-- title:
--   Ball G: pow mem ball
-- statement:
--   The Ball G construction uses the pow mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L127-L136

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc UpperTheory.ConvolutionTheory.Loc.BallG
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.Loc.BallG.pow_mem_ball {q : ℕ} {r : ValueGroupWithZero E} (hr : r < valuation E (q : E)) {u : GL (Fin n) E}
    (hu : u ∈ ball n r) : u ^ q ∈ ball n (r * valuation E (q : E)) := by sorry
