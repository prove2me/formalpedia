-- Prove2me | Theorems.hex_c7.hex_74.Thm_GlobalTheory_LowestTypes_int_count
-- name    : GlobalTheory.LowestTypes.int_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:26.186237+00:00
-- url     : https://prove2.me/theorems/c774e6e6-9ab1-56ae-9730-07f351f115e8
-- title:
--   Lowest Types: int count
-- statement:
--   The Lowest Types construction uses the int count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L304-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L304-L310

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

theorem GlobalTheory.LowestTypes.int_count (l m : List ℚ) {θ v c : ℚ} (h : ∃ k : ℤ, v = θ + k) (hc : ∃ k : ℤ, θ + c = k) :
    ∃ k : ℤ, v + below m v - below l v + c = k := by sorry
