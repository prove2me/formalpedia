-- Prove2me | Theorems.hex_d8.hex_ed.Thm_GlobalTheory_powerSeries_pow_eq_expand_zmod
-- name    : GlobalTheory.powerSeries_pow_eq_expand_zmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:33.10535+00:00
-- url     : https://prove2.me/theorems/d8ede061-f72d-4e88-b909-3d0d3f30c966
-- title:
--   Global Theory: power Series pow eq expand zmod
-- statement:
--   The Global Theory construction uses the power Series pow eq expand zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L6-L10

import Mathlib
import Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory

theorem GlobalTheory.powerSeries_pow_eq_expand_zmod (p : ℕ) [hp : Fact p.Prime] (g : PowerSeries (ZMod p)) :
    g ^ p = PowerSeries.expand p hp.out.ne_zero g := by sorry
