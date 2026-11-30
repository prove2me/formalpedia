-- Prove2me | Theorems.hex_d3.hex_16.Thm_GlobalTheory_T_contDiffOn_reframe
-- name    : GlobalTheory.T.contDiffOn_reframe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:00.443044+00:00
-- url     : https://prove2.me/theorems/d3167088-e07a-5669-be40-88bf2d5aa7da
-- title:
--   T: cont Diff On reframe
-- statement:
--   The T construction uses the cont Diff On reframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReframeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReframeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_0d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contDiffOn_reframe : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ (reframe τ γ) (cov B g) := by sorry
