-- Prove2me | Theorems.hex_69.hex_15.Thm_GlobalTheory_Shin_FreeHc_exists_row
-- name    : GlobalTheory.Shin.FreeHc.exists_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:40:35.402173+00:00
-- url     : https://prove2.me/theorems/6915ded1-5b45-4245-a1a6-ff0e4b013794
-- title:
--   Free Hc: exists row
-- statement:
--   The Free Hc construction uses the exists row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesHarishChandraInduction.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesHarishChandraInduction.lean#L70-L90

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharacterCosetSumEqZeroOfSubgroupSum
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_14.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMemEq
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesHarishChandraInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FreeHc
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.FreeHc.exists_row {m : ℕ} (hm : 0 < m) (f : Fin m → F) (hf : f ≠ 0) :
    ∃ z : GL (Fin m) F, eLast m hm ᵥ* (z : Matrix (Fin m) (Fin m) F) = f := by sorry
