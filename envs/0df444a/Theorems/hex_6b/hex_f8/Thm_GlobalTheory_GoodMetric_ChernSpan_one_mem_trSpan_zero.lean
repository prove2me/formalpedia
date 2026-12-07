-- Prove2me | Theorems.hex_6b.hex_f8.Thm_GlobalTheory_GoodMetric_ChernSpan_one_mem_trSpan_zero
-- name    : GlobalTheory.GoodMetric.ChernSpan.one_mem_trSpan_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:41.196076+00:00
-- url     : https://prove2.me/theorems/6bf87d9d-fe9a-56c7-a7ab-700675bbf3cc
-- title:
--   Chern Span: one mem tr Span zero
-- statement:
--   The Chern Span construction uses the one mem tr Span zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AevalWeightedHomogeneousChernMemChernCoefficient.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AevalWeightedHomogeneousChernMemChernCoefficient.lean#L14-L17

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMemStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpanStatement
import Definitions.hex_4f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpanStatement
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalWeightedHomogeneousChernMemChernCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem GlobalTheory.GoodMetric.ChernSpan.one_mem_trSpan_zero {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] :
    (1 : Mat m S → S) ∈ TrSpan m 0 S := by sorry
