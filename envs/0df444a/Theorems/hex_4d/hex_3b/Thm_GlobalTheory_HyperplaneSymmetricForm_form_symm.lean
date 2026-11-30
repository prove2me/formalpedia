-- Prove2me | Theorems.hex_4d.hex_3b.Thm_GlobalTheory_HyperplaneSymmetricForm_form_symm
-- name    : GlobalTheory.HyperplaneSymmetricForm.form_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:56.172877+00:00
-- url     : https://prove2.me/theorems/4d3bfe6b-710f-55ec-9cc9-8ad8377ddb09
-- title:
--   Hyperplane Symmetric Form: form symm
-- statement:
--   The Hyperplane Symmetric Form construction uses the form symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperplane.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperplane.lean#L57-L61

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.HyperplaneSymmetricForm

theorem GlobalTheory.HyperplaneSymmetricForm.form_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (x z : Fin n → ℂ) :
    star x ⬝ᵥ A *ᵥ z = (starRingEnd ℂ) (star z ⬝ᵥ A *ᵥ x) := by sorry
