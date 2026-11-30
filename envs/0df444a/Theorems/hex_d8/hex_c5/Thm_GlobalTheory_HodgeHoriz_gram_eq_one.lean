-- Prove2me | Theorems.hex_d8.hex_c5.Thm_GlobalTheory_HodgeHoriz_gram_eq_one
-- name    : GlobalTheory.HodgeHoriz.gram_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:15.362938+00:00
-- url     : https://prove2.me/theorems/d8c56c40-85b9-42f1-b046-278573a20769
-- title:
--   Hodge Horiz: gram eq one
-- statement:
--   The Hodge Horiz construction uses the gram eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L10-L16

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

theorem GlobalTheory.HodgeHoriz.gram_eq_one {n : ℕ} {H e : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ k l, form H (fun a => e a k) (fun a => e a l) = if k = l then 1 else 0) :
    eᵀ * H * eᴴᵀ = 1 := by sorry
