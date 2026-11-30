-- Prove2me | Theorems.hex_7a.hex_80.Thm_GlobalTheory_sum_piMatUnit_diag
-- name    : GlobalTheory.sum_piMatUnit_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:50.356427+00:00
-- url     : https://prove2.me/theorems/7a80aad3-bf35-563b-a126-30d0ef3aa3dc
-- title:
--   Global Theory: sum pi Mat Unit diag
-- statement:
--   The Global Theory construction uses the sum pi Mat Unit diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationsEqualTracesConjugate.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationsEqualTracesConjugate.lean#L45-L56

import Mathlib
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMulEqOfTraceEq
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.sum_piMatUnit_diag {I : Type} [Fintype I] [DecidableEq I] (m : ℕ) (τ : I) :
    ∑ i, piMatUnit m τ i i = Pi.single τ 1 := by sorry
