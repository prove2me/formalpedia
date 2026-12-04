-- Prove2me | Theorems.hex_a6.hex_13.Thm_P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_map_qminor__2765c007e931
-- name    : P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_map_qminor__2765c007e931
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:43.928475+00:00
-- url     : https://prove2.me/theorems/a613d0d1-b89d-5bdd-b014-2cbbb2f73456
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut HL MPos map qminor  2765c007e931: P2 M Formalism Fourier Decay Alt P Cut HL MPos map qminor  2765c007e931
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut HL MPos map qminor  2765c007e931 construction uses the P2 M Formalism Fourier Decay Alt P Cut HL MPos map qminor  2765c007e931 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L32-L42

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_map_qminor__2765c007e931 {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) {n t : ℕ}
    (Eu : Fin n → Fin n → A) (a b : Fin t → Fin n) (u : ℂ) :
    φ (qminor Eu a b u) = qminor (fun p q => φ (Eu p q)) a b u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutHL».«MPos».«map_qminor'» := P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_map_qminor__2765c007e931
