-- Prove2me | Theorems.hex_ba.hex_88.Thm_Formalism_L2_AlgTh_tensor_integral_torsion
-- name    : Formalism.L2.AlgTh.tensor_integral_torsion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:58:01.533516+00:00
-- url     : https://prove2.me/theorems/ba885d57-de29-5391-bb25-30bcb07fc795
-- title:
--   Alg Th: tensor integral torsion
-- statement:
--   The Alg Th construction uses the tensor integral torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L70-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L70-L141

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
open TensorIntegralTorsion
open Formalism.L2.Th1.H Formalism.L2.Th1.H.FormalGroupLawNegation Formalism.L2.Th1.GD

theorem Formalism.L2.AlgTh.tensor_integral_torsion : TensZEt := by sorry
