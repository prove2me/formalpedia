-- Prove2me | Theorems.hex_82.hex_eb.Thm_GlobalTheory_LowestTypes_isParam_ofBlocks
-- name    : GlobalTheory.LowestTypes.isParam_ofBlocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:28.517686+00:00
-- url     : https://prove2.me/theorems/82ebe91e-309d-5b36-92e2-00029d97c4bc
-- title:
--   Lowest Types: is Param of Blocks
-- statement:
--   The Lowest Types construction uses the is Param of Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L185-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L185-L215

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

theorem GlobalTheory.LowestTypes.isParam_ofBlocks {p q : ℕ} {l₁ l₂ : List ℚ} (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (s₁ : l₁.Pairwise (· > ·)) (s₂ : l₂.Pairwise (· > ·)) (nd : (l₁ ++ l₂).Nodup) (t : ℕ)
    (hc : ∀ e ∈ l₁ ++ l₂, ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k) :
    IsParam (ofBlocks l₁ l₂ : Ix p q → ℚ) := by sorry
