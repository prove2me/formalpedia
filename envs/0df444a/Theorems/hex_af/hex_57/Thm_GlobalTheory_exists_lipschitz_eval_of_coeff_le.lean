-- Prove2me | Theorems.hex_af.hex_57.Thm_GlobalTheory_exists_lipschitz_eval_of_coeff_le
-- name    : GlobalTheory.exists_lipschitz_eval_of_coeff_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:02.733073+00:00
-- url     : https://prove2.me/theorems/af57c3e7-95f5-4d98-ae68-2acaffab8af0
-- title:
--   Global Theory: exists lipschitz eval of coeff le
-- statement:
--   The Global Theory construction uses the exists lipschitz eval of coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L45-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialLipschitzCoefficientBound.lean#L45-L75

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory

theorem GlobalTheory.exists_lipschitz_eval_of_coeff_le (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ (P : MvPolynomial σ ℝ) (c : ℝ) (a b : σ → ℝ), P.totalDegree ≤ d →
      (∀ m, |P.coeff m| ≤ c) → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |eval a P - eval b P| ≤ n * c * ‖a - b‖ := by sorry
