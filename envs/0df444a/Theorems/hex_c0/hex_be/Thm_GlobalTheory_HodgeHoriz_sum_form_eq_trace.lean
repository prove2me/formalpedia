-- Prove2me | Theorems.hex_c0.hex_be.Thm_GlobalTheory_HodgeHoriz_sum_form_eq_trace
-- name    : GlobalTheory.HodgeHoriz.sum_form_eq_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:00.09171+00:00
-- url     : https://prove2.me/theorems/c0be7519-d7fc-546c-8370-c44e825698ee
-- title:
--   Hodge Horiz: sum form eq trace
-- statement:
--   The Hodge Horiz construction uses the sum form eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L18-L35

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz

theorem GlobalTheory.HodgeHoriz.sum_form_eq_trace {n : ℕ} {H e : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ k l, form H (fun a => e a k) (fun a => e a l) = if k = l then 1 else 0)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, form H (M *ᵥ fun a => e a i) (fun a => e a i) = M.trace := by sorry
