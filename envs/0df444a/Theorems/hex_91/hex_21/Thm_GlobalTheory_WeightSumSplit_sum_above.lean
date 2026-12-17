-- Prove2me | Theorems.hex_91.hex_21.Thm_GlobalTheory_WeightSumSplit_sum_above
-- name    : GlobalTheory.WeightSumSplit.sum_above
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:36:12.420473+00:00
-- url     : https://prove2.me/theorems/912125ac-a8a7-5cdc-b7f5-6a388f396169
-- title:
--   Weight Sum Split: sum above
-- statement:
--   The Weight Sum Split construction uses the sum above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumPairsEq.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumPairsEq.lean#L10-L16

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_cc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPairsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSumSplit

theorem GlobalTheory.WeightSumSplit.sum_above {N : ℕ} (i : Fin N) (c : ℤ) :
    (∑ j : Fin N, if i < j then c else 0) = ((N : ℤ) - 1 - (i : ℕ)) * c := by sorry
