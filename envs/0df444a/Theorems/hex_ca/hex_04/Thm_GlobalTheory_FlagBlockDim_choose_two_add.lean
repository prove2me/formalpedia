-- Prove2me | Theorems.hex_ca.hex_04.Thm_GlobalTheory_FlagBlockDim_choose_two_add
-- name    : GlobalTheory.FlagBlockDim.choose_two_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:17.349132+00:00
-- url     : https://prove2.me/theorems/ca044414-9674-5bce-8f4b-5bdc85d7565a
-- title:
--   Flag Block Dim: choose two add
-- statement:
--   The Flag Block Dim construction uses the choose two add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L11-L17

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CovTest GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagBlockDim

theorem GlobalTheory.FlagBlockDim.choose_two_add (j m : ℕ) : (j + m) * (j + m - 1) / 2 = j * m + j * (j - 1) / 2 + m * (m - 1) / 2 := by sorry
