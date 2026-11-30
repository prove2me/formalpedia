-- Prove2me | Theorems.hex_51.hex_55.Thm_GlobalTheory_LowestTypes_le_below_bot
-- name    : GlobalTheory.LowestTypes.le_below_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:17.180536+00:00
-- url     : https://prove2.me/theorems/515522ef-8ebb-5380-9c3e-ad240fce7114
-- title:
--   Lowest Types: le below bot
-- statement:
--   The Lowest Types construction uses the le below bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L352-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L352-L358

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

theorem GlobalTheory.LowestTypes.le_below_bot {l : List ℚ} {t : ℕ} {v : ℚ} (hs : l.Pairwise (· > ·))
    (h : ∀ e ∈ l, e ≤ -(((t : ℚ) + 1) / 2) ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k) (hv : v ∈ l) :
    (l.length : ℚ) - below l v ≤ 1 - ((t : ℚ) + 1) / 2 - v := by sorry
