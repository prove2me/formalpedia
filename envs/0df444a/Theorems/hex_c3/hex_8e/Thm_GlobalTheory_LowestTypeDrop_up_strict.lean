-- Prove2me | Theorems.hex_c3.hex_8e.Thm_GlobalTheory_LowestTypeDrop_up_strict
-- name    : GlobalTheory.LowestTypeDrop.up_strict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:03.714452+00:00
-- url     : https://prove2.me/theorems/c38e7ea4-386d-5c21-a197-8506723d4ca4
-- title:
--   Lowest Type Drop: up strict
-- statement:
--   The Lowest Type Drop construction uses the up strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L220-L224

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.up_strict (m e : ℚ) (hk : ∃ k : ℕ, e = m + k) (h : e ≠ m) : ∃ k : ℕ, e = m + 1 + k := by sorry
