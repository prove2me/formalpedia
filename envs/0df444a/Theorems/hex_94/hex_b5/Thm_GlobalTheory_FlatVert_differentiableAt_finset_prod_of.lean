-- Prove2me | Theorems.hex_94.hex_b5.Thm_GlobalTheory_FlatVert_differentiableAt_finset_prod_of
-- name    : GlobalTheory.FlatVert.differentiableAt_finset_prod_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:57.641934+00:00
-- url     : https://prove2.me/theorems/94b50e1f-b2a5-4518-8a9c-818760c9bef0
-- title:
--   Flat Vert: differentiable At finset prod of
-- statement:
--   The Flat Vert construction uses the differentiable At finset prod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapFlatDerivative.lean#L7-L16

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

theorem GlobalTheory.FlatVert.differentiableAt_finset_prod_of {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → F → ℝ} {x : F} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by sorry
