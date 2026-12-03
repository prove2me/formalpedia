-- Prove2me | Theorems.hex_c2.hex_43.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_zf_mul__560d899203d6
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_zf_mul__560d899203d6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:54:54.481943+00:00
-- url     : https://prove2.me/theorems/c243178c-754f-53f6-b62b-96f60b840edc
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 zf mul  560d899203d6: P2 M Formalism Fourier Decay Alt P MAx1 zf mul  560d899203d6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 zf mul  560d899203d6 construction uses the P2 M Formalism Fourier Decay Alt P MAx1 zf mul  560d899203d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L424-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L424-L425

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
omit hL

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_zf_mul__560d899203d6 (hL : D.Laws TT) {f g : D.R} (hf : ZF D f) (hg : ZF D g) : ZF D (f * g) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«zf_mul'» := P2M_Formalism_FourierDecayAlt_P_MAx1_zf_mul__560d899203d6
