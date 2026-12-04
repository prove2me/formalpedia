-- Prove2me | Theorems.hex_9d.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_dZbar_mul_leibniz
-- name    : Formalism.FourierDecayAlt.P.CutSE.JSW.dZbar_mul_leibniz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:05:17.640684+00:00
-- url     : https://prove2.me/theorems/9d3fba22-b4d3-524b-ba93-02f21a08f19d
-- title:
--   JSW: d Zbar mul leibniz
-- statement:
--   The JSW construction uses the d Zbar mul leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L61-L67

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.JSW.dZbar_mul_leibniz {φ f : ℂ → ℂ} {c : ℂ} (hφ : DifferentiableAt ℝ φ c) (hf : DifferentiableAt ℝ f c) :
    NF.dZb (fun w => φ w * f w) c = NF.dZb φ c * f c + φ c * NF.dZb f c := by sorry
