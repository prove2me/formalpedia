-- Prove2me | Theorems.hex_86.hex_be.Thm_P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_lowV_top__5c4deed903c6
-- name    : P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_lowV_top__5c4deed903c6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:59.676217+00:00
-- url     : https://prove2.me/theorems/86be7911-3cc3-599f-b533-55baf431d79b
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf low V top  5c4deed903c6: P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf low V top  5c4deed903c6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf low V top  5c4deed903c6 construction uses the P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf low V top  5c4deed903c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkCpt.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkCpt.lean#L78-L83

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkCptPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_lowV_top__5c4deed903c6 {k r : ℕ} (T : D.LevTower k r Wp Wq) (e : r = r + (r - r)) :
    U.lowV k r (r - r) (D.castV e T.base.z') = (T.bs r).z' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutEX».«MkCptPf».«lowV_top'» := P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_lowV_top__5c4deed903c6
