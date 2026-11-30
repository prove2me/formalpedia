-- Prove2me | Theorems.hex_bf.hex_e8.Thm_GlobalTheory_AltCoeffPow_dv_of_le
-- name    : GlobalTheory.AltCoeffPow.dv_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:00.409613+00:00
-- url     : https://prove2.me/theorems/bfe878ee-88ae-4dc5-8801-262cb09cb6a3
-- title:
--   Alt Coeff Pow: dv of le
-- statement:
--   The Alt Coeff Pow construction uses the dv of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L11-L21

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow

theorem GlobalTheory.AltCoeffPow.dv_of_le {k e : ℕ} (h : k ≤ e) (v : ℝ) :
    dv k e v = ((e - k).factorial : ℝ)⁻¹ * v ^ (e - k) := by sorry
