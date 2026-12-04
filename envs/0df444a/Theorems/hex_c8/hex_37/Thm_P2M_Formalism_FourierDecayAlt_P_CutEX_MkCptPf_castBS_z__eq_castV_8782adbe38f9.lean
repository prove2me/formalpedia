-- Prove2me | Theorems.hex_c8.hex_37.Thm_P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_castBS_z__eq_castV_8782adbe38f9
-- name    : P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_castBS_z__eq_castV_8782adbe38f9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:05.063406+00:00
-- url     : https://prove2.me/theorems/c837c5bd-da9a-5631-84fb-5700f5ed8153
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf cast BS z  eq cast V 8782adbe38f9: P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf cast BS z  eq cast V 8782adbe38f9
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf cast BS z  eq cast V 8782adbe38f9 construction uses the P2 M Formalism Fourier Decay Alt P Cut EX Mk Cpt Pf cast BS z  eq cast V 8782adbe38f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkCpt.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkCpt.lean#L31-L33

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

theorem P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_castBS_z__eq_castV_8782adbe38f9 {k a b : ℕ} (e : a = b) (Bs : B.RealPlaceData k a Wp Wq) : (castBS e Bs).z' = D.castV e Bs.z' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutEX».«MkCptPf».«castBS_z'_eq_castV» := P2M_Formalism_FourierDecayAlt_P_CutEX_MkCptPf_castBS_z__eq_castV_8782adbe38f9
