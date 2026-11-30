-- Prove2me | Theorems.hex_8e.hex_99.Thm_GlobalTheory_exists_weak_limit_of_separating
-- name    : GlobalTheory.exists_weak_limit_of_separating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:17.552879+00:00
-- url     : https://prove2.me/theorems/8e99afc8-c2e8-59de-86bc-72ef8c7705b0
-- title:
--   Global Theory: exists weak limit of separating
-- statement:
--   The Global Theory construction uses the exists weak limit of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfEvalEqZeroOnOpen.lean#L9-L37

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

theorem GlobalTheory.exists_weak_limit_of_separating {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : Set (V →ₗ[ℝ] ℝ)) (hs : ∀ z : V, z ≠ 0 → ∃ f ∈ s, f z ≠ 0)
    (G : ℝ → V) (hG : ∀ f ∈ s, ∃ L, Filter.Tendsto (fun R => f (G R)) Filter.atTop (nhds L)) :
    ∃ P : V, ∀ φ : V →ₗ[ℝ] ℝ, Filter.Tendsto (fun R => φ (G R)) Filter.atTop (nhds (φ P)) := by sorry
