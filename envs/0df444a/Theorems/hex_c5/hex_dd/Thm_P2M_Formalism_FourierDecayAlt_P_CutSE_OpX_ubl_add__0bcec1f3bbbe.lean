-- Prove2me | Theorems.hex_c5.hex_dd.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_add__0bcec1f3bbbe
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_add__0bcec1f3bbbe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:10:29.869343+00:00
-- url     : https://prove2.me/theorems/c5dd03cc-6580-57b5-b48b-6f8bd10893b1
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE Op X ubl add  0bcec1f3bbbe: P2 M Formalism Fourier Decay Alt P Cut SE Op X ubl add  0bcec1f3bbbe
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE Op X ubl add  0bcec1f3bbbe construction uses the P2 M Formalism Fourier Decay Alt P Cut SE Op X ubl add  0bcec1f3bbbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpX.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpX.lean#L36-L58

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_a8.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffIteratedFDerivBounded
import Definitions.hex_59.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsVecApply
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Definitions.hex_d7.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorFrame
import Definitions.hex_5f.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorEquivariance
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.P.CutSE.OpX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.AdmissibleLieWords PI.UnitaryCorollaryDerivatives.CRH
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_add__0bcec1f3bbbe {f₁ f₂ : B.Mat k r → E} {S : Set (B.Mat k r)} (hSG : S ⊆ B.GV k r) {n e γ : ℕ}
    (h₁ : UBL f₁ S n e γ) (h₂ : UBL f₂ S n e γ) : UBL (fun g => f₁ g + f₂ g) S n e γ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«OpX».«ubl_add'» := P2M_Formalism_FourierDecayAlt_P_CutSE_OpX_ubl_add__0bcec1f3bbbe
