-- Prove2me | Theorems.hex_97.hex_9e.Thm_GlobalTheory_IntegralAlgebraMapNormBound_main
-- name    : GlobalTheory.IntegralAlgebraMapNormBound.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:18.169223+00:00
-- url     : https://prove2.me/theorems/979eec74-4092-5e32-a05c-28ae3409e3be
-- title:
--   Integral Algebra Map Norm Bound: main
-- statement:
--   The Integral Algebra Map Norm Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L47-L49

import Mathlib
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralAlgebraMapNormBound
open Polynomial

theorem GlobalTheory.IntegralAlgebraMapNormBound.main : ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (x : PadicAlgCl l),
    IsIntegral ℤ_[l] x → ‖x‖ ≤ (1 : ℝ) := by sorry
