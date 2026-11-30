-- Prove2me | Theorems.hex_b7.hex_2b.Thm_GlobalTheory_T_mixed_integral_bound_unit_potentials
-- name    : GlobalTheory.T.mixed_integral_bound_unit_potentials
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:29:45.545802+00:00
-- url     : https://prove2.me/theorems/b72bfeac-bdf3-4fa1-a3a1-46a6b12c728b
-- title:
--   T: mixed integral bound unit potentials
-- statement:
--   The T construction uses the mixed integral bound unit potentials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentialsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentialsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mixed_integral_bound_unit_potentials : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Om : LocPot X) (w : X → ℝ) (v : Fin e → X → ℝ), IsPotential A Om → IsPsh A Om → A.Smooth w → (∀ x, w x ≤ 0) → IsPsh A (Om + LocPot.ofFun w) → (∀ i, A.Smooth (v i) ∧ (∀ x, -1 ≤ v i x ∧ v i x ≤ 0) ∧ IsPsh A (Om + LocPot.ofFun (v i))) → mInt A (fun i => Om + LocPot.ofFun (v i)) (fun x => -w x) ≤ mInt A (fun _ => Om) (fun x => -w x) + e * mInt A (fun _ => Om) (fun _ => 1) := by sorry
