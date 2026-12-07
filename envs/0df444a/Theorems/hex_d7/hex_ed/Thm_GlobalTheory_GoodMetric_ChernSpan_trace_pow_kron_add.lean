-- Prove2me | Theorems.hex_d7.hex_ed.Thm_GlobalTheory_GoodMetric_ChernSpan_trace_pow_kron_add
-- name    : GlobalTheory.GoodMetric.ChernSpan.trace_pow_kron_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:35.236881+00:00
-- url     : https://prove2.me/theorems/d7ed9eb1-45a7-5aeb-b187-42fd7c9c36b1
-- title:
--   Chern Span: trace pow kron add
-- statement:
--   The Chern Span construction uses the trace pow kron add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowFinProdKroneckerAddBinomial.lean#L24-L34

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

theorem GlobalTheory.GoodMetric.ChernSpan.trace_pow_kron_add {R : Type} [CommRing R] {M N : ℕ} (L : Matrix (Fin M) (Fin M) R)
    (L' : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    ((kron L 1 + kron 1 L') ^ i).trace =
      ∑ a ∈ Finset.range (i + 1), (i.choose a : R) * (L ^ a).trace * (L' ^ (i - a)).trace := by sorry
