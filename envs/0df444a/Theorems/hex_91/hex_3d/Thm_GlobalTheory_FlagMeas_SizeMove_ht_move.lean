-- Prove2me | Theorems.hex_91.hex_3d.Thm_GlobalTheory_FlagMeas_SizeMove_ht_move
-- name    : GlobalTheory.FlagMeas.SizeMove.ht_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:22:59.733137+00:00
-- url     : https://prove2.me/theorems/913da0a8-707b-5271-93f4-60e03a5c9139
-- title:
--   Size Move: ht move
-- statement:
--   The Size Move construction uses the ht move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L307-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L307-L379

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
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

theorem GlobalTheory.FlagMeas.SizeMove.ht_move {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (i : Fin (a + 1))
    (hS : (S i).FG) (xf : I.Gf) (g k : I.Ginf)
    (hg : ∀ v, ∀ y ∈ flagAt I S v i, uMat (g v) *ᵥ y ∈ flagAt I S v i) (hk : ∀ v, k v ∈ maxK (I.ε v)) :
    Formalism.HN.ht (bas I) (frm I (g * k, xf)) (S i) * (∏ v, detOn (uMat (g v)) (flagAt I S v i)) ^ 2 =
      Formalism.HN.ht (bas I) (frm I (1, xf)) (S i) := by sorry
