-- Prove2me | Theorems.hex_60.hex_4e.Thm_GlobalTheory_FlatVert_differentiableAt_inv_of
-- name    : GlobalTheory.FlatVert.differentiableAt_inv_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:36:53.756707+00:00
-- url     : https://prove2.me/theorems/604e96ab-9351-5c22-8235-335f007c7ab9
-- title:
--   Flat Vert: differentiable At inv of
-- statement:
--   The Flat Vert construction uses the differentiable At inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L27-L39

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

theorem GlobalTheory.FlatVert.differentiableAt_inv_of {n : Type} [Fintype n] [DecidableEq n] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F → Matrix n n ℝ} {x : F}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (h0 : (M x).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ i j) x := by sorry
