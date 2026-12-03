-- Prove2me | Theorems.hex_7d.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_eq
-- name    : Formalism.FourierDecayAlt.P.MAx1.D5.kap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:11:43.050872+00:00
-- url     : https://prove2.me/theorems/7dacac9b-55e5-580f-9f66-d8cbffcce1c4
-- title:
--   D5: kap eq
-- statement:
--   The D5 construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L933-L934
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L933-L934

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_04.hex_51.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
import Theorems.hex_5d.hex_d3.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_eq
import Theorems.hex_58.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_eq
import Theorems.hex_ae.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd10_kap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]

theorem Formalism.FourierDecayAlt.P.MAx1.D5.kap_eq (f : Ty P → ℂ) :
    kap P D f = Matrix.diagonal fun π => algebraMap ℂ (D.Pr) (f π) := by sorry
