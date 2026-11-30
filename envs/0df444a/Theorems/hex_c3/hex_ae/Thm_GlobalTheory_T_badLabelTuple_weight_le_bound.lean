-- Prove2me | Theorems.hex_c3.hex_ae.Thm_GlobalTheory_T_badLabelTuple_weight_le_bound
-- name    : GlobalTheory.T.badLabelTuple_weight_le_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:43.809971+00:00
-- url     : https://prove2.me/theorems/c3aecfc4-84ac-45e7-b558-eea6ffda32d7
-- title:
--   T: bad Label Tuple weight le bound
-- statement:
--   The T construction uses the bad Label Tuple weight le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadLabelTupleWeightLeBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadLabelTupleWeightLeBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadLabelTupleWeightLeBound
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadLabelTupleWeightLeBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.badLabelTuple_weight_le_bound : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (m q d : ℕ) (ι : Type) [Fintype ι] (L : ι → Lev g N) (τ : ι → (ZMod g)[X] → GG g N → ℂ) (ch : ι → Fin m → (ZMod g)ˣ), 100000 ≤ N → PrimeOK g q d → (∀ v, IsSeries (τ v)) → ∃ w : ℝ, conv (dirac - eGood τ ch) (tens fun v => (L v).e) 1 = (w : ℂ) * (tens fun v => (L v).e) 1 ∧ w ≤ badBound g (Fintype.card ι) m N ((min q d : ℕ) : ℝ) := by sorry
