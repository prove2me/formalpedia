-- Prove2me | Theorems.hex_6d.hex_2d.Thm_GlobalTheory_FlatClosed_extDeriv_om0
-- name    : GlobalTheory.FlatClosed.extDeriv_om0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:17.838699+00:00
-- url     : https://prove2.me/theorems/6d2d59e1-0f88-44e7-9915-ae81d7a700c8
-- title:
--   Flat Closed: ext Deriv om0
-- statement:
--   The Flat Closed construction uses the ext Deriv om0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L64-L77

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}

theorem GlobalTheory.FlatClosed.extDeriv_om0 : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ P ∈ cov B g, extDeriv (om0 τ) P = 0 := by sorry
