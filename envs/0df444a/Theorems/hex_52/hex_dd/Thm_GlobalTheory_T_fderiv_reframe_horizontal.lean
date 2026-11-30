-- Prove2me | Theorems.hex_52.hex_dd.Thm_GlobalTheory_T_fderiv_reframe_horizontal
-- name    : GlobalTheory.T.fderiv_reframe_horizontal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:18:59.208911+00:00
-- url     : https://prove2.me/theorems/52dde413-4b42-5e78-a3a3-42d367ed47ce
-- title:
--   T: fderiv reframe horizontal
-- statement:
--   The T construction uses the fderiv reframe horizontal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontalStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivReframeHorizontalStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontal
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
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

theorem GlobalTheory.T.fderiv_reframe_horizontal : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ P ∈ cov B g, ∀ v : E, fderiv ℝ (reframe τ γ) P (hor τ P v) = hor (fun b => moeb γ (τ b)) (reframe τ γ P) v := by sorry
