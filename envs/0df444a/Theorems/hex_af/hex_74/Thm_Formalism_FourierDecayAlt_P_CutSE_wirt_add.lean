-- Prove2me | Theorems.hex_af.hex_74.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_add
-- name    : Formalism.FourierDecayAlt.P.CutSE.wirt_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:24.367646+00:00
-- url     : https://prove2.me/theorems/af74f09e-ded8-5151-9baf-36af7d7a1967
-- title:
--   Cut SE: wirt add
-- statement:
--   The Cut SE construction uses the wirt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L37-L41

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Theorems.hex_ac.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_add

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

theorem Formalism.FourierDecayAlt.P.CutSE.wirt_add {f g : ℂ → ℂ} {t : ℂ} (b : Bool) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    CutSE.wirt b (fun s => f s + g s) t = CutSE.wirt b f t + CutSE.wirt b g t := by sorry
