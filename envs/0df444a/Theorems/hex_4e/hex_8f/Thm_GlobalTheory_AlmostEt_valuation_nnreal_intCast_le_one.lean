-- Prove2me | Theorems.hex_4e.hex_8f.Thm_GlobalTheory_AlmostEt_valuation_nnreal_intCast_le_one
-- name    : GlobalTheory.AlmostEt.valuation_nnreal_intCast_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:11:01.745651+00:00
-- url     : https://prove2.me/theorems/4e8f6c0b-97f0-5717-9275-1655f2e85e09
-- title:
--   Almost Et: valuation nnreal int Cast le one
-- statement:
--   The Almost Et construction uses the valuation nnreal int Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L14-L19

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.valuation_nnreal_intCast_le_one {L : Type} [Field L] (v : Valuation L ℝ≥0) (z : ℤ) : v (z : L) ≤ 1 := by sorry
