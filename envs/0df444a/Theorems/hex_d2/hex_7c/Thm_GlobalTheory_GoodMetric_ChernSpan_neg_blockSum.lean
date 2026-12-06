-- Prove2me | Theorems.hex_d2.hex_7c.Thm_GlobalTheory_GoodMetric_ChernSpan_neg_blockSum
-- name    : GlobalTheory.GoodMetric.ChernSpan.neg_blockSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:49.340619+00:00
-- url     : https://prove2.me/theorems/d27c1286-8b14-58c0-b1e8-a9cbe91a72d3
-- title:
--   Chern Span: neg block Sum
-- statement:
--   The Chern Span construction uses the neg block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyRevNegFinSumBlockDiagonalMatrix.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyRevNegFinSumBlockDiagonalMatrix.lean#L11-L15

import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem GlobalTheory.GoodMetric.ChernSpan.neg_blockSum {R : Type} [CommRing R] {M N : ℕ} (a : Matrix (Fin M) (Fin M) R)
    (b : Matrix (Fin N) (Fin N) R) : -(blockSum a b) = blockSum (-a) (-b) := by sorry
