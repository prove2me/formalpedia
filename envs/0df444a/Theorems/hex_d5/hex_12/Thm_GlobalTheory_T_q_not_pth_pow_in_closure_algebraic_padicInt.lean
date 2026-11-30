-- Prove2me | Theorems.hex_d5.hex_12.Thm_GlobalTheory_T_q_not_pth_pow_in_closure_algebraic_padicInt
-- name    : GlobalTheory.T.q_not_pth_pow_in_closure_algebraic_padicInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:03:59.733068+00:00
-- url     : https://prove2.me/theorems/d51250af-f33e-4fbd-b4d7-02a879282e09
-- title:
--   T: q not pth pow in closure algebraic padic Int
-- statement:
--   The T construction uses the q not pth pow in closure algebraic padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QNotPthPowInClosureAlgebraicPadicIntStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QNotPthPowInClosureAlgebraicPadicIntStatement.lean#L7-L10

import Mathlib
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicInt
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_d8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.q_not_pth_pow_in_closure_algebraic_padicInt : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ b ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x | IsAlgZp p x}),
      b ^ p ≠ algebraMap (O0 p) Ω (qO p) := by sorry
