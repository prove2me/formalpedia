-- Prove2me | Theorems.hex_63.hex_e3.Thm_GlobalTheory_totallyComplex_of_root_quadratic_neg_disc
-- name    : GlobalTheory.totallyComplex_of_root_quadratic_neg_disc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:03.590593+00:00
-- url     : https://prove2.me/theorems/63e33e64-031a-4bde-b9e3-116da874bfe1
-- title:
--   Global Theory: totally Complex of root quadratic neg disc
-- statement:
--   The Global Theory construction uses the totally Complex of root quadratic neg disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexOfRootQuadraticNegDisc.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexOfRootQuadraticNegDisc.lean#L6-L17

import Mathlib
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory

theorem GlobalTheory.totallyComplex_of_root_quadratic_neg_disc :
    ∀ (K : Type) [Field K] [NumberField K] (x : K) (a b : ℤ), x ^ 2 + (a : K) * x + (b : K) = 0 →
    a ^ 2 < 4 * b → NumberField.IsTotallyComplex K := by sorry
