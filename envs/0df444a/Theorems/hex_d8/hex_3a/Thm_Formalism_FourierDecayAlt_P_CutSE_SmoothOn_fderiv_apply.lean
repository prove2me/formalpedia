-- Prove2me | Theorems.hex_d8.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_fderiv_apply
-- name    : Formalism.FourierDecayAlt.P.CutSE.SmoothOn.fderiv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:20:18.905883+00:00
-- url     : https://prove2.me/theorems/d83a0646-6eff-5ce7-8a03-f54451c27d62
-- title:
--   Smooth On: fderiv apply
-- statement:
--   The Smooth On construction uses the fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L19-L23

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.SmoothOn.fderiv_apply {f : ℂ → ℂ} (hf : SmoothOn f) (v : ℂ) : SmoothOn (fun t => fderiv ℝ f t v) := by sorry
