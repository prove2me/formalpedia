-- Prove2me | Theorems.hex_6f.hex_8d.Thm_GlobalTheory_T_frobenius_preserves_integer_ring
-- name    : GlobalTheory.T.frobenius_preserves_integer_ring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:38:15.400986+00:00
-- url     : https://prove2.me/theorems/6f8da02e-5504-5cbb-a256-17403de2241d
-- title:
--   T: frobenius preserves integer ring
-- statement:
--   The T construction uses the frobenius preserves integer ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPreservesIntegerRingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPreservesIntegerRingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRing
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ea.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_preserves_integer_ring : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ), ∀ x ∈ intR p K r, frobR p K r x ∈ intR p K r := by sorry
