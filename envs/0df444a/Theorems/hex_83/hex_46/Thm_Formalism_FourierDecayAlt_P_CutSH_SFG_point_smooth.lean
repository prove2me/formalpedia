-- Prove2me | Theorems.hex_83.hex_46.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_point_smooth
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.point_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:35.729198+00:00
-- url     : https://prove2.me/theorems/8346ca03-9f59-5fd6-8faf-ccfa1cc954d9
-- title:
--   SFG: point smooth
-- statement:
--   The SFG construction uses the point smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSH_SFG_PtSmooth.lean#L36-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSH_SFG_PtSmooth.lean#L36-L90

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.point_smooth : PtSmooth := by sorry
