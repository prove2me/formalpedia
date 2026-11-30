-- Prove2me | Theorems.hex_77.hex_27.Thm_GlobalTheory_LowestTypes_forall_ofBlocks
-- name    : GlobalTheory.LowestTypes.forall_ofBlocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:28.034809+00:00
-- url     : https://prove2.me/theorems/77277dfc-ff69-5a3d-b9c1-0d2dcfe2fb00
-- title:
--   Lowest Types: forall of Blocks
-- statement:
--   The Lowest Types construction uses the forall of Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L172-L177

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

theorem GlobalTheory.LowestTypes.forall_ofBlocks {p q : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (f g : ℚ → ℚ) (R : ℚ → ℚ → Prop) (hf : ∀ v ∈ l₁, R v (f v)) (hg : ∀ v ∈ l₂, R v (g v))
    (a : Ix p q) : R (ofBlocks l₁ l₂ a) (ofBlocks (l₁.map f) (l₂.map g) a) := by sorry
