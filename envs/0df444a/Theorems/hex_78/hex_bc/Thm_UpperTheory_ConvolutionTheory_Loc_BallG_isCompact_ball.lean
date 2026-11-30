-- Prove2me | Theorems.hex_78.hex_bc.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_isCompact_ball
-- name    : UpperTheory.ConvolutionTheory.Loc.BallG.isCompact_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:37.879988+00:00
-- url     : https://prove2.me/theorems/78bc6f79-d9e1-40be-9de8-13e2c1134e53
-- title:
--   Ball G: is Compact ball
-- statement:
--   The Ball G construction uses the is Compact ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L116-L125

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

theorem UpperTheory.ConvolutionTheory.Loc.BallG.isCompact_ball {r : ValueGroupWithZero E} (hr : r < 1) : IsCompact (ball n r) := by sorry
