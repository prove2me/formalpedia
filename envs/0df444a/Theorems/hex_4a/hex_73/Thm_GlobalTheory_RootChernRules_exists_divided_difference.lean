-- Prove2me | Theorems.hex_4a.hex_73.Thm_GlobalTheory_RootChernRules_exists_divided_difference
-- name    : GlobalTheory.RootChernRules.exists_divided_difference
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:49.067853+00:00
-- url     : https://prove2.me/theorems/4a73b8b2-9a52-5e8a-b23f-4e40b11801ad
-- title:
--   Root Chern Rules: exists divided difference
-- statement:
--   The Root Chern Rules construction uses the exists divided difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedDifference.lean#L23-L39

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.RootChernRules
variable {R : Type*} [CommRing R]

theorem GlobalTheory.RootChernRules.exists_divided_difference (k : ℕ) (y w z : R) : ∃ H : R,
    (∑ i ∈ Finset.range k, y ^ i * z ^ (k - 1 - i)) -
        (∑ i ∈ Finset.range k, y ^ i * w ^ (k - 1 - i)) = (z - w) * H ∧
    (∑ i ∈ Finset.range k, y ^ i * z ^ (k - 1 - i)) -
        (∑ i ∈ Finset.range k, w ^ i * z ^ (k - 1 - i)) = (y - w) * H ∧
    (∑ i ∈ Finset.range k, w ^ i * z ^ (k - 1 - i)) -
        (∑ i ∈ Finset.range k, y ^ i * w ^ (k - 1 - i)) = (z - y) * H := by sorry
