-- Prove2me | Theorems.hex_64.hex_66.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_typeNormMeas_of_typeComm_houseMeas
-- name    : Formalism.FourierDecayAlt.P.CutBP.TNM.typeNormMeas_of_typeComm_houseMeas
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:09:50.168252+00:00
-- url     : https://prove2.me/theorems/6466c105-0272-5a39-a295-1feaceb8b83f
-- title:
--   TNM: type Norm Meas of type Comm house Meas
-- statement:
--   The TNM construction uses the type Norm Meas of type Comm house Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasMain.lean#L63-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasMain.lean#L63-L239

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.TNM.typeNormMeas_of_typeComm_houseMeas (hTC : TypeComm) (hHM : HouseMeas) : TDM.TypeNormMeas := by sorry
