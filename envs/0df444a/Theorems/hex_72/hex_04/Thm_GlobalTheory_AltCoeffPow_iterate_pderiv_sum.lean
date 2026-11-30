-- Prove2me | Theorems.hex_72.hex_04.Thm_GlobalTheory_AltCoeffPow_iterate_pderiv_sum
-- name    : GlobalTheory.AltCoeffPow.iterate_pderiv_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:31.785868+00:00
-- url     : https://prove2.me/theorems/7204a9e7-545a-4cd3-b943-2979a6368919
-- title:
--   Alt Coeff Pow: iterate pderiv sum
-- statement:
--   The Alt Coeff Pow construction uses the iterate pderiv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L68-L72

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

theorem GlobalTheory.AltCoeffPow.iterate_pderiv_sum {α β : Type} (i : α) (s : Finset β) (f : β → MvPolynomial α ℝ) (m : ℕ) :
    (pderiv i)^[m] (∑ b ∈ s, f b) = ∑ b ∈ s, (pderiv i)^[m] (f b) := by sorry
