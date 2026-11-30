-- Prove2me | Theorems.hex_bd.hex_13.Thm_GlobalTheory_T_gradient_boundary_potential_bound
-- name    : GlobalTheory.T.gradient_boundary_potential_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:45.911133+00:00
-- url     : https://prove2.me/theorems/bd1384fc-b96a-5b4a-b238-5464d9c49033
-- title:
--   T: gradient boundary potential bound
-- statement:
--   The T construction uses the gradient boundary potential bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientBoundaryPotentialBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientBoundaryPotentialBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gradient_boundary_potential_bound : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsPotential A K → IsPosPot A K → IsBoundary A L s D → ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, gradSqAt ψ (rComp L s i) z w ≤ C * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w := by sorry
