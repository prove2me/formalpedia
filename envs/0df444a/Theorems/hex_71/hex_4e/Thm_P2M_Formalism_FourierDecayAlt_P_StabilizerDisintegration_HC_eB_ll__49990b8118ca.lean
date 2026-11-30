-- Prove2me | Theorems.hex_71.hex_4e.Thm_P2M_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_eB_ll__49990b8118ca
-- name    : P2M_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_eB_ll__49990b8118ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:51.645482+00:00
-- url     : https://prove2.me/theorems/714e432d-44cc-5175-9dc7-dcec4adb72e1
-- title:
--   P2 M Formalism Fourier Decay Alt P Stabilizer Disintegration HC e B ll  49990b8118ca: P2 M Formalism Fourier Decay Alt P Stabilizer Disintegration HC e B ll  49990b8118ca
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Stabilizer Disintegration HC e B ll  49990b8118ca construction uses the P2 M Formalism Fourier Decay Alt P Stabilizer Disintegration HC e B ll  49990b8118ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormRankZeroApply.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormRankZeroApply.lean#L91-L92

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_eB_ll__49990b8118ca (a : Fin r) : eB k r 0 (Sum.inl (Sum.inl a)) = eI k r a := by sorry

alias «Formalism».«FourierDecayAlt».«P».«StabilizerDisintegration».«HC».«eB_ll'» := P2M_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_eB_ll__49990b8118ca
