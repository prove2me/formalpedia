-- Prove2me | Theorems.hex_a8.hex_de.Thm_GlobalTheory_exists_poly_limit_of_tendsto_on_open
-- name    : GlobalTheory.exists_poly_limit_of_tendsto_on_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:23:50.94105+00:00
-- url     : https://prove2.me/theorems/a8deb43a-cd94-4b73-89d1-587bd1e1b1ac
-- title:
--   Global Theory: exists poly limit of tendsto on open
-- statement:
--   The Global Theory construction uses the exists poly limit of tendsto on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L54-L74

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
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

theorem GlobalTheory.exists_poly_limit_of_tendsto_on_open :
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) (F : ℝ → MvPolynomial σ ℝ) (U : Set (σ → ℝ)), IsOpen U → U.Nonempty → (∀ R, (F R).totalDegree ≤ d) → (∀ x ∈ U, ∃ L, Filter.Tendsto (fun R => eval x (F R)) Filter.atTop (nhds L)) → ∃ P : MvPolynomial σ ℝ, P.totalDegree ≤ d ∧ (∀ m, Filter.Tendsto (fun R => (F R).coeff m) Filter.atTop (nhds (P.coeff m))) ∧ ∀ x, Filter.Tendsto (fun R => eval x (F R)) Filter.atTop (nhds (eval x P)) := by sorry
