-- Prove2me | Theorems.hex_cb.hex_dd.Thm_GlobalTheory_T_bounded_subgroup_finite_cosets
-- name    : GlobalTheory.T.bounded_subgroup_finite_cosets
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:57:08.03166+00:00
-- url     : https://prove2.me/theorems/cbdd4424-d190-550f-becc-de278846bca3
-- title:
--   T: bounded subgroup finite cosets
-- statement:
--   The T construction uses the bounded subgroup finite cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosetsStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosetsStatement.lean#L8-L12

import Mathlib
import Definitions.hex_11.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosets
import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bounded_subgroup_finite_cosets : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L →
    ∀ (n : ℕ) (B : Subgroup (GL (Fin n) L)) (c : ℝ),
      (∀ z ∈ B, ∀ i j, ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c) →
      ∃ T : Finset (GL (Fin n) L), (∀ t ∈ T, t ∈ B) ∧ ∀ z ∈ B, ∃ t ∈ T, t⁻¹ * z ∈ GlobalTheory.LKLoc.KintK p L n := by sorry
