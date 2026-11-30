-- Prove2me | Theorems.hex_63.hex_52.Thm_P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26
-- name    : P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:12.224794+00:00
-- url     : https://prove2.me/theorems/63522999-4d63-51f0-b4aa-3c47bbbd5d22
-- title:
--   P2 M Formalism Fourier Decay Alt P PBJ Fub fa mp  60cfeb385a26: P2 M Formalism Fourier Decay Alt P PBJ Fub fa mp  60cfeb385a26
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBJ Fub fa mp  60cfeb385a26 construction uses the P2 M Formalism Fourier Decay Alt P PBJ Fub fa mp  60cfeb385a26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L377-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L377-L389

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

theorem P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26 (τ : Equiv.Perm (Fin s)) (N : Matrix (Fin p) (Fin p) ℂ) (hN : Complex.normSq N.det = 1) :
    MeasurePreserving (fun y : Fin s → Fin p → ℂ => Matrix.of.symm (U.wP τ * Matrix.of y * N)) volume volume := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBJ».«Fub».«fa_mp'» := P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26
