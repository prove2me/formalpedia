-- Prove2me | Theorems.hex_90.hex_c7.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_precompR_lsmul
-- name    : Formalism.FourierDecayAlt.P.JCx4.mc_precompR_lsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:32.622161+00:00
-- url     : https://prove2.me/theorems/90c7c423-32f8-5289-8650-01d12010c214
-- title:
--   JCx4: mc precomp R lsmul
-- statement:
--   The JCx4 construction uses the mc precomp R lsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L727-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L727-L731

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

theorem Formalism.FourierDecayAlt.P.JCx4.mc_precompR_lsmul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR V =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] F) →L[ℝ] (V →L[ℝ] F)) := by sorry
