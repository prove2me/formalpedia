-- Prove2me | Theorems.hex_54.hex_91.Thm_P2M_GlobalTheory_GoodMetric_ChernSpan_kron_pow__98a3f1af684d
-- name    : P2M_GlobalTheory_GoodMetric_ChernSpan_kron_pow__98a3f1af684d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:29.804842+00:00
-- url     : https://prove2.me/theorems/5491abdd-6ab1-599f-8205-cb3f36f8220f
-- title:
--   P2 M Global Theory Good Metric Chern Span kron pow  98a3f1af684d: P2 M Global Theory Good Metric Chern Span kron pow  98a3f1af684d
-- statement:
--   The P2 M Global Theory Good Metric Chern Span kron pow  98a3f1af684d construction uses the P2 M Global Theory Good Metric Chern Span kron pow  98a3f1af684d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L12-L16

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowFinProdKroneckerAddBinomial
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem P2M_GlobalTheory_GoodMetric_ChernSpan_kron_pow__98a3f1af684d {R : Type} [CommRing R] {M N : ℕ} (a : Matrix (Fin M) (Fin M) R)
    (b : Matrix (Fin N) (Fin N) R) (n : ℕ) : kron a b ^ n = kron (a ^ n) (b ^ n) := by sorry

alias «GlobalTheory».«GoodMetric».«ChernSpan».«kron_pow'» := P2M_GlobalTheory_GoodMetric_ChernSpan_kron_pow__98a3f1af684d
