-- Prove2me | Theorems.hex_a0.hex_70.Thm_GlobalTheory_PolarU_sum_ite_val
-- name    : GlobalTheory.PolarU.sum_ite_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:20:57.69714+00:00
-- url     : https://prove2.me/theorems/a070909c-867f-5f44-88da-80b5c3745bbc
-- title:
--   Polar U: sum ite val
-- statement:
--   The Polar U construction uses the sum ite val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitP.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitP.lean#L15-L27

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PolarU
variable {p q : ℕ}

theorem GlobalTheory.PolarU.sum_ite_val {n : ℕ} (m : ℕ) (g : ℕ → ℂ) :
    (∑ j : Fin n, if m = (j : ℕ) then g j else 0) = if m < n then g m else 0 := by sorry
