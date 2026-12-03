-- Prove2me | Theorems.hex_49.hex_32.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair__d3421e6ea639
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair__d3421e6ea639
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:55:05.822518+00:00
-- url     : https://prove2.me/theorems/49329e1f-12cf-54e1-931f-13fe8bd0e821
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 D7 x Ex pair  d3421e6ea639: P2 M Formalism Fourier Decay Alt P MAx1 D7 x Ex pair  d3421e6ea639
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 D7 x Ex pair  d3421e6ea639 construction uses the P2 M Formalism Fourier Decay Alt P MAx1 D7 x Ex pair  d3421e6ea639 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L3660-L3662
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L3660-L3662

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_15.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_Mx7_xEx_pair__9b8c59969b7c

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair__d3421e6ea639 (P : Par) (π : Ty P) (Y : ℂ) (l j : ℕ) (hl : l ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) :
    xEx P {j} π Y = xEx P {l, j} π Y * (Y + (rho P π l : ℂ)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«D7».«xEx_pair'» := P2M_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair__d3421e6ea639
