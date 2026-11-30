-- Prove2me | Theorems.hex_a3.hex_28.Thm_GlobalTheory_AltCoeffPow_eval_detE
-- name    : GlobalTheory.AltCoeffPow.eval_detE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:05.346935+00:00
-- url     : https://prove2.me/theorems/a328b4fc-e39f-43fc-9947-f38661dae2ef
-- title:
--   Alt Coeff Pow: eval det E
-- statement:
--   The Alt Coeff Pow construction uses the eval det E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L99-L105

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

theorem GlobalTheory.AltCoeffPow.eval_detE {N : ℕ} (n : Fin N → ℕ) (v : Fin N → ℝ) :
    eval v (detE n) = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, dv 0 (n (σ j)) (v j) := by sorry
