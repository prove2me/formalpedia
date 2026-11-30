-- Prove2me | Theorems.hex_84.hex_3c.Thm_GlobalTheory_OrbitSpan_coeff_mem_of_eval_mem
-- name    : GlobalTheory.OrbitSpan.coeff_mem_of_eval_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:09:57.290007+00:00
-- url     : https://prove2.me/theorems/843cbdb4-d82f-5369-9e59-7c9e07eefaeb
-- title:
--   Orbit Span: coeff mem of eval mem
-- statement:
--   The Orbit Span construction uses the coeff mem of eval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoefficientSpaceEqSpanOrbitExtremalVector.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoefficientSpaceEqSpanOrbitExtremalVector.lean#L14-L38

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitSpan
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
open scoped Classical Pointwise Matrix

theorem GlobalTheory.OrbitSpan.coeff_mem_of_eval_mem {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A] (M : Submodule K A)
    (p : Polynomial A) (h : ∀ c : ℕ, p.eval (c : A) ∈ M) (k : ℕ) : p.coeff k ∈ M := by sorry
