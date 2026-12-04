-- Prove2me | Theorems.hex_94.hex_34.Thm_Formalism_L2_AlgTh_XiTorsion_opU_fsum
-- name    : Formalism.L2.AlgTh.XiTorsion.opU_fsum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:15:28.14866+00:00
-- url     : https://prove2.me/theorems/94341048-bcc9-5e41-b538-534a8546915d
-- title:
--   Xi Torsion: op U fsum
-- statement:
--   The Xi Torsion construction uses the op U fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/DvdOfNormIntCastLt.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/DvdOfNormIntCastLt.lean#L34-L36

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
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
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiTorsion
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.AlgTh.XiTorsion.opU_fsum {ι : Type} (H : Sesq V) (x : V) (S : Finset ι) (G : ι → V → ℂ) (z : V) :
    opU H x (fun v => ∑ i ∈ S, G i v) z = ∑ i ∈ S, opU H x (G i) z := by sorry
