-- Prove2me | Theorems.hex_9c.hex_82.Thm_GlobalTheory_LowestTypes_shiftNu_blattner
-- name    : GlobalTheory.LowestTypes.shiftNu_blattner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:19.571191+00:00
-- url     : https://prove2.me/theorems/9c828597-5674-5425-bead-70f8b998b5a4
-- title:
--   Lowest Types: shift Nu blattner
-- statement:
--   The Lowest Types construction uses the shift Nu blattner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L133-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L133-L170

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

theorem GlobalTheory.LowestTypes.shiftNu_blattner {p q : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (nd : (l₁ ++ l₂).Nodup) (c : ℚ) :
    shiftNu c (blattner (ofBlocks l₁ l₂ : Ix p q → ℚ)) =
      ofBlocks (l₁.map fun v => v + below l₂ v - below l₁ v - 1 / 2 + ((p : ℚ) - q) / 2 - c)
        (l₂.map fun v => v + below l₁ v - below l₂ v - 1 / 2 + ((q : ℚ) - p) / 2 + c) := by sorry
