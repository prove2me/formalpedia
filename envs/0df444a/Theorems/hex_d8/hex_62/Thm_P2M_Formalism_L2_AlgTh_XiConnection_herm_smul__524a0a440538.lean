-- Prove2me | Theorems.hex_d8.hex_62.Thm_P2M_Formalism_L2_AlgTh_XiConnection_herm_smul__524a0a440538
-- name    : P2M_Formalism_L2_AlgTh_XiConnection_herm_smul__524a0a440538
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:15:41.454779+00:00
-- url     : https://prove2.me/theorems/d862d517-8061-5100-b3d0-8cdd9d5de337
-- title:
--   P2 M Formalism L2 Alg Th Xi Connection herm smul  524a0a440538: P2 M Formalism L2 Alg Th Xi Connection herm smul  524a0a440538
-- statement:
--   The P2 M Formalism L2 Alg Th Xi Connection herm smul  524a0a440538 construction uses the P2 M Formalism L2 Alg Th Xi Connection herm smul  524a0a440538 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/XiConn.lean#L30-L32

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiConnection
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_Formalism_L2_AlgTh_XiConnection_herm_smul__524a0a440538 (H : Sesq V) (s : ℂ) (hs : s * conj s = 1) (x y : V) : H (s • x) (s • y) = H x y := by sorry

alias «Formalism».«L2».«AlgTh».«XiConnection».«herm_smul'» := P2M_Formalism_L2_AlgTh_XiConnection_herm_smul__524a0a440538
