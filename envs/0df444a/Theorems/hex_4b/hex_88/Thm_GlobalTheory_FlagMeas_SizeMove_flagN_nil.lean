-- Prove2me | Theorems.hex_4b.hex_88.Thm_GlobalTheory_FlagMeas_SizeMove_flagN_nil
-- name    : GlobalTheory.FlagMeas.SizeMove.flagN_nil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:22.94513+00:00
-- url     : https://prove2.me/theorems/4b887c9a-1eac-54b0-aa8d-d9658101bb8e
-- title:
--   Size Move: flag N nil
-- statement:
--   The Size Move construction uses the flag N nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L71-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L71-L104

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
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.SizeMove.flagN_nil {ε : Fin n → Bool} {a : ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
    (h0 : W 0 = ⊥) (hm : Monotone W) {u : Formalism.REAL.UJ ε} (hu : u ∈ flagN ε W) (i : Fin (a + 1)) :
    (∀ y ∈ W i, uMat u *ᵥ y ∈ W i) ∧ ∀ y ∈ W i, ((Matrix.toLin' (uMat u) - 1) ^ (i : ℕ)) y = 0 := by sorry
