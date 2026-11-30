-- Prove2me | Theorems.hex_c5.hex_a1.Thm_GlobalTheory_Shin_FreeHc_hyp_eq
-- name    : GlobalTheory.Shin.FreeHc.hyp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:12.630424+00:00
-- url     : https://prove2.me/theorems/c5a1ba7b-58ce-4f1e-ad52-87f7e6dad1e3
-- title:
--   Free Hc: hyp eq
-- statement:
--   The Free Hc construction uses the hyp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesHarishChandraInduction.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesHarishChandraInduction.lean#L48-L68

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

theorem GlobalTheory.Shin.FreeHc.hyp_eq {m : ℕ} (hm : 0 < m) :
    {x : GL (Fin m) F | ∀ i j : Fin m, (j : ℕ) + 1 < m →
      (x : Matrix (Fin m) (Fin m) F) i j = (1 : Matrix (Fin m) (Fin m) F) i j} = fixSet (eLast m hm) := by sorry
