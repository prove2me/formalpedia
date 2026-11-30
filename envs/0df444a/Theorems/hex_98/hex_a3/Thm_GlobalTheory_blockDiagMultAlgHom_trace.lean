-- Prove2me | Theorems.hex_98.hex_a3.Thm_GlobalTheory_blockDiagMultAlgHom_trace
-- name    : GlobalTheory.blockDiagMultAlgHom_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:38.096022+00:00
-- url     : https://prove2.me/theorems/98a3efae-ddc1-42b8-a8b2-899d8dac31b9
-- title:
--   Global Theory: block Diag Mult Alg Hom trace
-- statement:
--   The Global Theory construction uses the block Diag Mult Alg Hom trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgHomTraceEqSumMultTrace.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgHomTraceEqSumMultTrace.lean#L31-L38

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

theorem GlobalTheory.blockDiagMultAlgHom_trace (k : Type) [Field k] (N : ℕ) (n m : Fin N → ℕ)
    (x : Π i, Matrix (Fin (n i)) (Fin (n i)) k) :
    (blockDiagMultAlgHom k N n m x).trace = ∑ i, (m i : k) * (x i).trace := by sorry
