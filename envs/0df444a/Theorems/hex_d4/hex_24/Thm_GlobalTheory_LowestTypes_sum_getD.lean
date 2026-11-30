-- Prove2me | Theorems.hex_d4.hex_24.Thm_GlobalTheory_LowestTypes_sum_getD
-- name    : GlobalTheory.LowestTypes.sum_getD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:22.403245+00:00
-- url     : https://prove2.me/theorems/d4243b2a-5605-5164-a58a-fd8d9b4b1931
-- title:
--   Lowest Types: sum get D
-- statement:
--   The Lowest Types construction uses the sum get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L116-L121

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes

theorem GlobalTheory.LowestTypes.sum_getD {p : ℕ} {l : List ℚ} (h : l.length = p) (f : ℚ → ℚ) :
    ∑ i : Fin p, f (l.getD i 0) = (l.map f).sum := by sorry
