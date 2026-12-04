-- Prove2me | Theorems.hex_9c.hex_3b.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_fderiv_conv
-- name    : Formalism.FourierDecayAlt.P.JCx4.mc_fderiv_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:24.380468+00:00
-- url     : https://prove2.me/theorems/9c3b6fbc-5e46-5f1f-b376-8046c4e46b79
-- title:
--   JCx4: mc fderiv conv
-- statement:
--   The JCx4 construction uses the mc fderiv conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L733-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L733-L740

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open MeasureTheory
open scoped Convolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem Formalism.FourierDecayAlt.P.JCx4.mc_fderiv_conv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ρ : V → ℝ) (hρ : Continuous ρ) (h : V → F) (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] (fderiv ℝ h) := by sorry
