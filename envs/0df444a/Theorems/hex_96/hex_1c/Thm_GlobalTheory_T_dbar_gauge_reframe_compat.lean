-- Prove2me | Theorems.hex_96.hex_1c.Thm_GlobalTheory_T_dbar_gauge_reframe_compat
-- name    : GlobalTheory.T.dbar_gauge_reframe_compat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:00:10.023892+00:00
-- url     : https://prove2.me/theorems/961cae90-253d-59ac-bd7e-afd21d73d4d4
-- title:
--   T: dbar gauge reframe compat
-- statement:
--   The T construction uses the dbar gauge reframe compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarGaugeReframeCompatStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarGaugeReframeCompatStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompat
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompatStatement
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

theorem GlobalTheory.T.dbar_gauge_reframe_compat : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → DifferentiableOn ℝ s (cov B g) → ∀ P ∈ cov B g, dbarV (gauge n τ γ s) P = frameAt n τ γ P.1 (dbarV s (reframe τ γ P)) := by sorry
