-- Prove2me | Theorems.hex_be.hex_e3.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_kron_right_pow
-- name    : GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.kron_right_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:00.177355+00:00
-- url     : https://prove2.me/theorems/bee3d17c-d536-5c68-9bdb-480f242f8c49
-- title:
--   Trace Wedge Sq: kron right pow
-- statement:
--   The Trace Wedge Sq construction uses the kron right pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L132-L137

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

theorem GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.kron_right_pow (L : Matrix (Fin M) (Fin M) R) (m : ℕ) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin M) (Fin M) R) L) ^ m =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin M) (Fin M) R) (L ^ m) := by sorry
