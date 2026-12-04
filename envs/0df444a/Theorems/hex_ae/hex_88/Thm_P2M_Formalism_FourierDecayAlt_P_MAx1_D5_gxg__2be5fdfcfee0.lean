-- Prove2me | Theorems.hex_ae.hex_88.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D5_gxg__2be5fdfcfee0
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_D5_gxg__2be5fdfcfee0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:28.490418+00:00
-- url     : https://prove2.me/theorems/ae886ea3-82e8-519b-a09a-86a88c0a6950
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 D5 gxg  2be5fdfcfee0: P2 M Formalism Fourier Decay Alt P MAx1 D5 gxg  2be5fdfcfee0
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 D5 gxg  2be5fdfcfee0 construction uses the P2 M Formalism Fourier Decay Alt P MAx1 D5 gxg  2be5fdfcfee0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L1539-L1539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L1539-L1539

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_aa.hex_a7.Thm_P2M_Formalism_FourierDecayAlt_P_Mx5_gxg__a708469c7be0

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

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_D5_gxg__2be5fdfcfee0 (Y : ℂ) (Z : A P D) : ggA P D * xA P D Y * (ggiA P D * Z) = xA P D Y * Z := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«D5».«gxg'» := P2M_Formalism_FourierDecayAlt_P_MAx1_D5_gxg__2be5fdfcfee0
