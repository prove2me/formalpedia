-- Prove2me | Theorems.hex_d0.hex_f5.Thm_GlobalTheory_T_bounded_pluriharmonic_extends_smoothly
-- name    : GlobalTheory.T.bounded_pluriharmonic_extends_smoothly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:09:17.195596+00:00
-- url     : https://prove2.me/theorems/d0f5be96-4d9c-48b4-95a8-a4d8d8252ae6
-- title:
--   T: bounded pluriharmonic extends smoothly
-- statement:
--   The T construction uses the bounded pluriharmonic extends smoothly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothlyStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothlyStatement.lean#L11-L12

import Mathlib
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_36.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothlyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bounded_pluriharmonic_extends_smoothly : ∀ (e : ℕ) (M : Man e), M.FromSec → ∀ (σ : Fin (M.n + 1)) (Θ : LocPot (M.X σ)) (u : M.X σ → ℝ) (C : ℝ), IsPotential (M.A σ) Θ → (M.A σ).SmoothOn (M.Z σ)ᶜ u → (∀ j, ∀ y ∈ ((M.A σ).chart j).target, ((M.A σ).chart j).symm y ∉ M.Z σ → ∀ w, GlobalTheory.Mean4O.leviAt (M.A σ) (Θ + LocPot.ofFun u) j y w = 0) → (∀ x, x ∉ M.Z σ → |u x| ≤ C * Real.log (M.r σ x)) → ∃ g : M.X σ → ℝ, (M.A σ).Smooth g ∧ ∀ x, x ∉ M.Z σ → g x = u x := by sorry
