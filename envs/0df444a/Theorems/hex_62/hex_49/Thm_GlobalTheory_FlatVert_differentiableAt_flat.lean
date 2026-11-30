-- Prove2me | Theorems.hex_62.hex_49.Thm_GlobalTheory_FlatVert_differentiableAt_flat
-- name    : GlobalTheory.FlatVert.differentiableAt_flat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:04.745668+00:00
-- url     : https://prove2.me/theorems/6249441e-39ca-40ba-a7c7-4b88c05c542c
-- title:
--   Flat Vert: differentiable At flat
-- statement:
--   The Flat Vert construction uses the differentiable At flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L65-L95

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.FlatVert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.FlatVert.differentiableAt_flat {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (z : Fin g → ℂ) :
    DifferentiableAt ℝ (flat τ) (b, z) := by sorry
