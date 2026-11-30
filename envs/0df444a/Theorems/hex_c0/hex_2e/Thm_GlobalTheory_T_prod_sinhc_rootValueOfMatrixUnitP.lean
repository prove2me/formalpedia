-- Prove2me | Theorems.hex_c0.hex_2e.Thm_GlobalTheory_T_prod_sinhc_rootValueOfMatrixUnitP
-- name    : GlobalTheory.T.prod_sinhc_rootValueOfMatrixUnitP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:47:13.923547+00:00
-- url     : https://prove2.me/theorems/c02ef727-4c37-5093-9629-8b9ef5a4d271
-- title:
--   T: prod sinhc root Value Of Matrix Unit P
-- statement:
--   The T construction uses the prod sinhc root Value Of Matrix Unit P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdSinhcRootValueOfMatrixUnitPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdSinhcRootValueOfMatrixUnitPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_49.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitP
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_sinhc_rootValueOfMatrixUnitP : ∀ (p q : ℕ) (h : ℕ → ℝ), ∏ ab : PIx p q, shc (rootP h ab.1) = (∏ i ∈ Finset.range (min p q), shc (2 * h i) * shc (h i) ^ (2 * (max p q - min p q))) * ∏ i ∈ Finset.range (min p q), ∏ j ∈ Finset.range (min p q), if i < j then (shc (h i - h j) * shc (h i + h j)) ^ 2 else 1 := by sorry
