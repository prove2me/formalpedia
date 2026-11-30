-- Prove2me | Theorems.hex_7c.hex_73.Thm_GlobalTheory_LowestTypes_below_le_add
-- name    : GlobalTheory.LowestTypes.below_le_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:43:22.294144+00:00
-- url     : https://prove2.me/theorems/7c732235-6450-5301-a66d-ceadd211d077
-- title:
--   Lowest Types: below le add
-- statement:
--   The Lowest Types construction uses the below le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L89-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L89-L114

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

theorem GlobalTheory.LowestTypes.below_le_add {l : List ℚ} {θ u v : ℚ} (nd : l.Nodup) (h : ∀ e ∈ l, ∃ k : ℤ, e = θ + k)
    (hu : ∃ k : ℤ, u = θ + k) (hv : ∃ k : ℤ, v = θ + k) (huv : u ≤ v) :
    below l v ≤ below l u + (v - u) := by sorry
