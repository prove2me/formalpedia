-- Prove2me | Theorems.hex_a2.hex_01.Thm_GlobalTheory_T_sum_alternating_card_elementarySublattices_above
-- name    : GlobalTheory.T.sum_alternating_card_elementarySublattices_above
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:43.71313+00:00
-- url     : https://prove2.me/theorems/a20131ad-9455-456a-8c0f-d8399d0c7184
-- title:
--   T: sum alternating card elementary Sublattices above
-- statement:
--   The T construction uses the sum alternating card elementary Sublattices above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumAlternatingCardElementarySublatticesAboveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumAlternatingCardElementarySublatticesAboveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAlternatingCardElementarySublatticesAbove
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAlternatingCardElementarySublatticesAboveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_alternating_card_elementarySublattices_above : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (n : ℕ) (L M : Lat O K r), 1 ≤ n → M ∈ subIdx n L → ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (qRes O : ℂ) ^ (k * (k - 1) / 2) * (({M' | M' ∈ subElem k L ∧ M.1 ≤ M'.1} : Set (Lat O K r)).ncard : ℂ) = 0 := by sorry
