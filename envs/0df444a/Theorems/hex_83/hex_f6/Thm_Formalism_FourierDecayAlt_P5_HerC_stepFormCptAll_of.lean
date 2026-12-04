-- Prove2me | Theorems.hex_83.hex_f6.Thm_Formalism_FourierDecayAlt_P5_HerC_stepFormCptAll_of
-- name    : Formalism.FourierDecayAlt.P5.HerC.stepFormCptAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:03:57.700012+00:00
-- url     : https://prove2.me/theorems/83f6a53f-3d4b-52e6-ba8c-01c9476f9bfc
-- title:
--   Her C: step Form Cpt All of
-- statement:
--   The Her C construction uses the step Form Cpt All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmPActualCptOfOuter.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmPActualCptOfOuter.lean#L110-L114

import Definitions.hex_6f.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfStepForm
import Definitions.hex_0b.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfOuter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.HerC.stepFormCptAll_of (hSD : StepDensCptAll) (hFO : FormIntOuterCpt) : StepFormCptAll := by sorry
