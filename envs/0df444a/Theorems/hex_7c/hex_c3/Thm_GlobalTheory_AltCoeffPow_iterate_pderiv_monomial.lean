-- Prove2me | Theorems.hex_7c.hex_c3.Thm_GlobalTheory_AltCoeffPow_iterate_pderiv_monomial
-- name    : GlobalTheory.AltCoeffPow.iterate_pderiv_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:21.149338+00:00
-- url     : https://prove2.me/theorems/7cc3e792-29b5-4a7d-8315-986e8c1555d4
-- title:
--   Alt Coeff Pow: iterate pderiv monomial
-- statement:
--   The Alt Coeff Pow construction uses the iterate pderiv monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L56-L66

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

theorem GlobalTheory.AltCoeffPow.iterate_pderiv_monomial {α : Type} [DecidableEq α] (i : α) (s : α →₀ ℕ) (c : ℝ) (m : ℕ) :
    (pderiv i)^[m] (monomial s c) =
      monomial (s - Finsupp.single i m) (c * ((s i).descFactorial m : ℝ)) := by sorry
