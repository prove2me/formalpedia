-- Prove2me | Theorems.hex_a4.hex_4e.Thm_GlobalTheory_LowestTypeDrop_block_bounds
-- name    : GlobalTheory.LowestTypeDrop.block_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:29.35378+00:00
-- url     : https://prove2.me/theorems/a44eb57a-692c-4254-9095-4ae3f298dbc2
-- title:
--   Lowest Type Drop: block bounds
-- statement:
--   The Lowest Type Drop construction uses the block bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L197-L203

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

theorem GlobalTheory.LowestTypeDrop.block_bounds (t : ℕ) : ∀ e ∈ block t, -(((t : ℚ) + 1) / 2) < e ∧ e < ((t : ℚ) + 1) / 2 := by sorry
