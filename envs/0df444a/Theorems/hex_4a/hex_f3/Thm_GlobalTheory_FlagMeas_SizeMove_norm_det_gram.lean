-- Prove2me | Theorems.hex_4a.hex_f3.Thm_GlobalTheory_FlagMeas_SizeMove_norm_det_gram
-- name    : GlobalTheory.FlagMeas.SizeMove.norm_det_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:15.581607+00:00
-- url     : https://prove2.me/theorems/4af3b6a7-2006-53e8-835d-d2ff6e37a9f9
-- title:
--   Size Move: norm det gram
-- statement:
--   The Size Move construction uses the norm det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L186-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L186-L243

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable (I : AutInst)

theorem GlobalTheory.FlagMeas.SizeMove.norm_det_gram (x : I.GA) (w : InfinitePlace I.E) {r : ℕ} (e : Fin r → Fin I.n → I.E) :
    (Formalism.HN.gramPl (bas I) (frm I x) w e).det.re =
      ‖(Matrix.of fun a b =>
        star ((uMat (x.1 (w.comap (algebraMap I.F I.E))))⁻¹ *ᵥ crd I (w.comap (algebraMap I.F I.E)) (e a)) ⬝ᵥ
          ((uMat (x.1 (w.comap (algebraMap I.F I.E))))⁻¹ *ᵥ crd I (w.comap (algebraMap I.F I.E)) (e b))).det‖ := by sorry
