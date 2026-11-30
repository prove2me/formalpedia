-- Prove2me | Theorems.hex_bc.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_fub_core
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.fub_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:26:00.342262+00:00
-- url     : https://prove2.me/theorems/bc7bd7dc-b184-5e1c-93a7-e1e8b9c456e6
-- title:
--   Fub: fub core
-- statement:
--   The Fub construction uses the fub core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L613-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L613-L651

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.fub_core (β : ℂ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ) (σb : Equiv.Perm (Fin s)) (db : Fin s → ℂ)
    (Ψ : G.Mat (p + s) → V)
    (hint : Integrable (fun η : U.XiH (p + s) 0 (sigQ σh σb) =>
      U.psiH β (sigQ σh σb) η • Ψ (U.ZjH (p := p + s) (s := 0) (sigQ σh σb) (dQ dh db) η (fun x => x.elim0)))
      (U.muXiH (p + s) 0 (sigQ σh σb))) :
    U.PhiTop (p := p + s) (s := 0) β (sigQ σh σb) (dQ dh db) Ψ (fun x => x.elim0) =
      U.PhiTop (p := s) (s := 0) β σb db (U.PhiTop (p := p) (s := s) β σh dh Ψ) (fun x => x.elim0) := by sorry
