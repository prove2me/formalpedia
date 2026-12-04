-- Prove2me | Theorems.hex_9c.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_wirt__6940b01e8f18
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_wirt__6940b01e8f18
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:10.756821+00:00
-- url     : https://prove2.me/theorems/9cb826b0-d7ef-541a-8408-a73fa467d795
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE Smooth On wirt  6940b01e8f18: P2 M Formalism Fourier Decay Alt P Cut SE Smooth On wirt  6940b01e8f18
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE Smooth On wirt  6940b01e8f18 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE Smooth On wirt  6940b01e8f18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L25-L28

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

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_wirt__6940b01e8f18 {f : ℂ → ℂ} (hf : SmoothOn f) (b : Bool) : SmoothOn (CutSE.wirt b f) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«SmoothOn».«wirt'» := P2M_Formalism_FourierDecayAlt_P_CutSE_SmoothOn_wirt__6940b01e8f18
