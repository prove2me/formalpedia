-- Prove2me | Theorems.hex_56.hex_77.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_lowW_sigQ
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.lowW_sigQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:16:15.57456+00:00
-- url     : https://prove2.me/theorems/56779772-7961-412b-961a-a9a3404c7294
-- title:
--   Fub: low W sig Q
-- statement:
--   The Fub construction uses the low W sig Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L177-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L177-L232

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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.lowW_sigQ (v : U.LW (sigQ σh σb) → ℂ) :
    U.lowW (sigQ σh σb) v = U.blk2 (U.lowW σh (v1 σh σb v)) 0 (Am σh σb v) (U.lowW σb (v2 σh σb v)) := by sorry
