-- Prove2me | Theorems.hex_bd.hex_27.Thm_P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fb_mp__354baa6230c2
-- name    : P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fb_mp__354baa6230c2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:11.991133+00:00
-- url     : https://prove2.me/theorems/bd2773cc-8dba-563b-b8a4-03d759511d8f
-- title:
--   P2 M Formalism Fourier Decay Alt P PBJ Fub fb mp  354baa6230c2: P2 M Formalism Fourier Decay Alt P PBJ Fub fb mp  354baa6230c2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBJ Fub fb mp  354baa6230c2 construction uses the P2 M Formalism Fourier Decay Alt P PBJ Fub fb mp  354baa6230c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L391-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L391-L405

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fb_mp__354baa6230c2 (M : Matrix (Fin p) (Fin p) ℂ) (hM : Complex.normSq M.det = 1) :
    MeasurePreserving (fun y : Fin p → Fin s → ℂ => Matrix.of.symm (M * Matrix.of y)) volume volume := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBJ».«Fub».«fb_mp'» := P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fb_mp__354baa6230c2
