-- Prove2me | Theorems.hex_cb.hex_1f.Thm_GlobalTheory_divAlg_clear_denominators
-- name    : GlobalTheory.divAlg_clear_denominators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:26.271273+00:00
-- url     : https://prove2.me/theorems/cb1f25ee-03aa-4d06-a4df-b22876067cb4
-- title:
--   Global Theory: div Alg clear denominators
-- statement:
--   The Global Theory construction uses the div Alg clear denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLattice.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLattice.lean#L6-L31

import Mathlib
import Definitions.hex_ff.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionAlgebraOrderNoSmallLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.divAlg_clear_denominators {B : Type} [Ring B] [Algebra ℚ B] {O : Type} [Ring O]
    (ι : O →+* B) (v : B) (hv : v ∈ Submodule.span ℚ (Set.range ι)) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : O, ι c = (n : ℚ) • v := by sorry
