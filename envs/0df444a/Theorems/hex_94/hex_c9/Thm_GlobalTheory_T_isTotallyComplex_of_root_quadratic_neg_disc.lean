-- Prove2me | Theorems.hex_94.hex_c9.Thm_GlobalTheory_T_isTotallyComplex_of_root_quadratic_neg_disc
-- name    : GlobalTheory.T.isTotallyComplex_of_root_quadratic_neg_disc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:20.586197+00:00
-- url     : https://prove2.me/theorems/94c98766-9796-54a5-b8d0-3c318c100f00
-- title:
--   T: is Totally Complex of root quadratic neg disc
-- statement:
--   The T construction uses the is Totally Complex of root quadratic neg disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexOfRootQuadraticNegDiscStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexOfRootQuadraticNegDiscStatement.lean#L6-L8

import Mathlib
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDisc
import Mathlib
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTotallyComplex_of_root_quadratic_neg_disc : ∀ (K : Type) [Field K] [NumberField K] (x : K) (a b : ℤ), x ^ 2 + (a : K) * x + (b : K) = 0 →
    a ^ 2 < 4 * b → NumberField.IsTotallyComplex K := by sorry
