-- Prove2me | Theorems.hex_c1.hex_2d.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_mul_emb_apply
-- name    : GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.mul_emb_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:06:35.052031+00:00
-- url     : https://prove2.me/theorems/c12d364c-4721-5460-804a-ca37a5f499f0
-- title:
--   Trace Wedge Sq: mul emb apply
-- statement:
--   The Trace Wedge Sq construction uses the mul emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L56-L59

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.mul_emb_apply {n : Type} (A : Matrix n (Fin M × Fin M) R) (x : n) (r : Pair M) :
    (A * emb R M) x r = A x (r.1.1, r.1.2) - A x (r.1.2, r.1.1) := by sorry
