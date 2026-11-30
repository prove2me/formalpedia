-- Prove2me | Theorems.hex_92.hex_d5.Thm_GlobalTheory_LowestTypes_exists_neg_part
-- name    : GlobalTheory.LowestTypes.exists_neg_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:28.213152+00:00
-- url     : https://prove2.me/theorems/92d5bc41-29e9-5902-aeb9-e6677f311ad8
-- title:
--   Lowest Types: exists neg part
-- statement:
--   The Lowest Types construction uses the exists neg part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L242-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L242-L265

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

theorem GlobalTheory.LowestTypes.exists_neg_part {l : List ℚ} (hs : l.Pairwise (· ≥ ·))
    (h : ∀ v ∈ l, v ≤ 0 ∧ ∃ k : ℤ, v = k) :
    ∃ (a : List ℤ) (m : ℕ), (∀ v ∈ a, v < 0) ∧ a.Pairwise (· ≥ ·) ∧
      l = List.replicate m 0 ++ a.map (fun v : ℤ => (v : ℚ)) := by sorry
