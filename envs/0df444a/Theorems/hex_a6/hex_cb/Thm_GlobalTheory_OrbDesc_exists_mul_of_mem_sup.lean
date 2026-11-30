-- Prove2me | Theorems.hex_a6.hex_cb.Thm_GlobalTheory_OrbDesc_exists_mul_of_mem_sup
-- name    : GlobalTheory.OrbDesc.exists_mul_of_mem_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:30.109677+00:00
-- url     : https://prove2.me/theorems/a6cb01ed-d052-5b3a-93f2-e15312c5f3c6
-- title:
--   Orb Desc: exists mul of mem sup
-- statement:
--   The Orb Desc construction uses the exists mul of mem sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L116-L129

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc
variable {H : Type} [Group H]

theorem GlobalTheory.OrbDesc.exists_mul_of_mem_sup {L N : Subgroup H} (hLN : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) {k : H}
    (hk : k ∈ L ⊔ N) : ∃ n ∈ N, ∃ l ∈ L, k = n * l := by sorry
