-- Prove2me | Theorems.hex_aa.hex_3e.Thm_P2M_GlobalTheory_MatDeriv_trace_adjugate_mul_eq_sum_perm__7640c5ddc54e
-- name    : P2M_GlobalTheory_MatDeriv_trace_adjugate_mul_eq_sum_perm__7640c5ddc54e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:58.19333+00:00
-- url     : https://prove2.me/theorems/aa3e7fe8-2970-571e-9041-56797c303956
-- title:
--   P2 M Global Theory Mat Deriv trace adjugate mul eq sum perm  7640c5ddc54e: P2 M Global Theory Mat Deriv trace adjugate mul eq sum perm  7640c5ddc54e
-- statement:
--   The P2 M Global Theory Mat Deriv trace adjugate mul eq sum perm  7640c5ddc54e construction uses the P2 M Global Theory Mat Deriv trace adjugate mul eq sum perm  7640c5ddc54e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugate.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivDetEqTraceAdjugate.lean#L12-L30

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatDeriv

theorem P2M_GlobalTheory_MatDeriv_trace_adjugate_mul_eq_sum_perm__7640c5ddc54e {r : ℕ} (A D : Matrix (Fin r) (Fin r) ℂ) :
    (A.adjugate * D).trace = ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ j) j) • D (σ i) i := by sorry

alias «GlobalTheory».«MatDeriv».«trace_adjugate_mul_eq_sum_perm'» := P2M_GlobalTheory_MatDeriv_trace_adjugate_mul_eq_sum_perm__7640c5ddc54e
