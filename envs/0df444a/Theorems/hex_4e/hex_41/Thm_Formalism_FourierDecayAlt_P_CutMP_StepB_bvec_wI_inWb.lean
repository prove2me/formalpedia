-- Prove2me | Theorems.hex_4e.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_bvec_wI_inWb
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.bvec_wI_inWb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:28:07.300733+00:00
-- url     : https://prove2.me/theorems/4e41ee9b-e34e-56c0-9eec-bf509859b591
-- title:
--   Step B: bvec w I in Wb
-- statement:
--   The Step B construction uses the bvec w I in Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepBRules.lean#L38-L45

import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_43.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QminorZero
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.bvec_wI_inWb (v : Fin (k + 1)) : inWb k r (bvec (wI k r v)) := by sorry
