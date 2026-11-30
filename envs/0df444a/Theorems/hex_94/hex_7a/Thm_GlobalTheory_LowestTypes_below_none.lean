-- Prove2me | Theorems.hex_94.hex_7a.Thm_GlobalTheory_LowestTypes_below_none
-- name    : GlobalTheory.LowestTypes.below_none
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:27:51.116219+00:00
-- url     : https://prove2.me/theorems/947adab1-93d3-5a90-9495-39d62710738a
-- title:
--   Lowest Types: below none
-- statement:
--   The Lowest Types construction uses the below none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L46-L52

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

theorem GlobalTheory.LowestTypes.below_none {l : List ℚ} {v : ℚ} (h : ∀ e ∈ l, v ≤ e) : below l v = 0 := by sorry
