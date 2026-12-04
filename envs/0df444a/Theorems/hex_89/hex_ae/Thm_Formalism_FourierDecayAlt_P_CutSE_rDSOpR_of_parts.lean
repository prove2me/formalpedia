-- Prove2me | Theorems.hex_89.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSOpR_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDSOpR_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:48:06.762439+00:00
-- url     : https://prove2.me/theorems/89ae02d5-7b8d-5579-8f8b-e26573a9d903
-- title:
--   Cut SE: r DSOp R of parts
-- statement:
--   The Cut SE construction uses the r DSOp R of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpR.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpR.lean#L107-L119

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_66.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpM
import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rDSOpR_of_parts (hG : RDSOpRGrp) (hX : RDSOpX) (hR : RDSRhR) (hC : RDSComp0) : RDSOpR := by sorry
