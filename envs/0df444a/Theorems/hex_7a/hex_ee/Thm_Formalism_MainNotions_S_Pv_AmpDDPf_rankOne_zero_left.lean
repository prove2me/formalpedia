-- Prove2me | Theorems.hex_7a.hex_ee.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_rankOne_zero_left
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.rankOne_zero_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:48:25.794381+00:00
-- url     : https://prove2.me/theorems/7aee246b-8449-563c-a773-45100dff2fe2
-- title:
--   Amp DDPf: rank One zero left
-- statement:
--   The Amp DDPf construction uses the rank One zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/IntegralRankOneProd.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/IntegralRankOneProd.lean#L100-L102

import Definitions.hex_e6.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPiLeOne
import Definitions.hex_d1.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_IntegralRankOneProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD

theorem Formalism.MainNotions.S.Pv.AmpDDPf.rankOne_zero_left {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u : F) : (innerSL ℂ (0 : E)).smulRight u = 0 := by sorry
