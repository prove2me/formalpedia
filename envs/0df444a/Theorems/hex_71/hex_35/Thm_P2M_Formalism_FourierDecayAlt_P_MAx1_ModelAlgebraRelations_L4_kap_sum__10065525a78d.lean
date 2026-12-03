-- Prove2me | Theorems.hex_71.hex_35.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_kap_sum__10065525a78d
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_kap_sum__10065525a78d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:54:31.292514+00:00
-- url     : https://prove2.me/theorems/71351b06-0b85-5b68-b9be-86d466a25a3d
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 Model Algebra Relations L4 kap sum  10065525a78d: P2 M Formalism Fourier Decay Alt P MAx1 Model Algebra Relations L4 kap sum  10065525a78d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 Model Algebra Relations L4 kap sum  10065525a78d construction uses the P2 M Formalism Fourier Decay Alt P MAx1 Model Algebra Relations L4 kap sum  10065525a78d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L2987-L2992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L2987-L2992

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_53.hex_5e.Thm_P2M_Formalism_FourierDecayAlt_P_Mx6_L4_kap_sum__1aec61f2ed62

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L4
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_kap_sum__10065525a78d (s : Finset ℕ) (f : ℕ → Ty P → ℂ) :
    kap P D (fun π => ∑ l ∈ s, f l π) = ∑ l ∈ s, kap P D (f l) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«ModelAlgebraRelations».«L4».«kap_sum'» := P2M_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_kap_sum__10065525a78d
