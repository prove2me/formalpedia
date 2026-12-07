-- Prove2me | Theorems.hex_5c.hex_b2.Thm_P2M_GlobalTheory_GoodMetric_ChernSpan_trace_kron__536a40eaff3f
-- name    : P2M_GlobalTheory_GoodMetric_ChernSpan_trace_kron__536a40eaff3f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:12.471493+00:00
-- url     : https://prove2.me/theorems/5cb2a84a-0cf4-5963-95c9-cb2c2cf3b95b
-- title:
--   P2 M Global Theory Good Metric Chern Span trace kron  536a40eaff3f: P2 M Global Theory Good Metric Chern Span trace kron  536a40eaff3f
-- statement:
--   The P2 M Global Theory Good Metric Chern Span trace kron  536a40eaff3f construction uses the P2 M Global Theory Good Metric Chern Span trace kron  536a40eaff3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L18-L22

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

theorem P2M_GlobalTheory_GoodMetric_ChernSpan_trace_kron__536a40eaff3f {R : Type} [CommRing R] {M N : ℕ} (a : Matrix (Fin M) (Fin M) R)
    (b : Matrix (Fin N) (Fin N) R) : (kron a b).trace = a.trace * b.trace := by sorry

alias «GlobalTheory».«GoodMetric».«ChernSpan».«trace_kron'» := P2M_GlobalTheory_GoodMetric_ChernSpan_trace_kron__536a40eaff3f
