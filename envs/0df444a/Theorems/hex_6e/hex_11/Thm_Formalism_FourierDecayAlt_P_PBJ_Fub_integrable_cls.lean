-- Prove2me | Theorems.hex_6e.hex_11.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_integrable_cls
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.integrable_cls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:24:41.01428+00:00
-- url     : https://prove2.me/theorems/6e116a26-cd66-5e72-ab76-b6af059f62f5
-- title:
--   Fub: integrable cls
-- statement:
--   The Fub construction uses the integrable cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L659-L690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L659-L690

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.integrable_cls {n : ℕ} (β : ℂ) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0)
    (Ψ : G.Mat n → V) (hΨ : KCls Ψ) :
    Integrable (fun η : U.XiH n 0 σ => U.psiH β σ η • Ψ (U.ZjH σ d η (fun x => x.elim0))) (U.muXiH n 0 σ) := by sorry
