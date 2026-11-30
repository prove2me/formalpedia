-- Prove2me | Theorems.hex_57.hex_75.Thm_GlobalTheory_exists_algHom_trace_eq_sum_mult_trace
-- name    : GlobalTheory.exists_algHom_trace_eq_sum_mult_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:41.050457+00:00
-- url     : https://prove2.me/theorems/5775b11b-89c2-4341-bfeb-dd821a945a1b
-- title:
--   Global Theory: exists alg Hom trace eq sum mult trace
-- statement:
--   The Global Theory construction uses the exists alg Hom trace eq sum mult trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgHomTraceEqSumMultTrace.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgHomTraceEqSumMultTrace.lean#L40-L52

import Mathlib
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgHomTraceEqSumMultTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.exists_algHom_trace_eq_sum_mult_trace : ∀ (k : Type) [Field k] (N : ℕ) (n m : Fin N → ℕ) (d : ℕ),
    ∑ i, m i * n i = d → ∃ ρ : (Π i, Matrix (Fin (n i)) (Fin (n i)) k) →ₐ[k] Matrix (Fin d) (Fin d) k,
      ∀ x, (ρ x).trace = ∑ i, (m i : k) * (x i).trace := by sorry
