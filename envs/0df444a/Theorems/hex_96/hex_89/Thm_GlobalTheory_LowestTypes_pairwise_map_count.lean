-- Prove2me | Theorems.hex_96.hex_89.Thm_GlobalTheory_LowestTypes_pairwise_map_count
-- name    : GlobalTheory.LowestTypes.pairwise_map_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:18.386128+00:00
-- url     : https://prove2.me/theorems/96897f9d-3e06-5035-a60f-2baf00fa9b3f
-- title:
--   Lowest Types: pairwise map count
-- statement:
--   The Lowest Types construction uses the pairwise map count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L294-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L294-L302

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

theorem GlobalTheory.LowestTypes.pairwise_map_count {l m : List ℚ} {θ : ℚ} (hs : l.Pairwise (· > ·))
    (h : ∀ e ∈ l, ∃ k : ℤ, e = θ + k) (c : ℚ) :
    (l.map fun v => v + below m v - below l v + c).Pairwise (· ≥ ·) := by sorry
