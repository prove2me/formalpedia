-- Prove2me | Theorems.hex_97.hex_95.Thm_GlobalTheory_PowerDifferenceNorm_norm_pow_sub_pow_lt_one_of_ultra
-- name    : GlobalTheory.PowerDifferenceNorm.norm_pow_sub_pow_lt_one_of_ultra
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:26:45.178097+00:00
-- url     : https://prove2.me/theorems/9795f020-a7ea-5896-8fb3-e55dcadabe2e
-- title:
--   Power Difference Norm: norm pow sub pow lt one of ultra
-- statement:
--   The Power Difference Norm construction uses the norm pow sub pow lt one of ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPowSubPowLtOneOfUltra.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPowSubPowLtOneOfUltra.lean#L8-L25

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_79.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPowSubPowLtOneOfUltra
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerDifferenceNorm

theorem GlobalTheory.PowerDifferenceNorm.norm_pow_sub_pow_lt_one_of_ultra {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by sorry
