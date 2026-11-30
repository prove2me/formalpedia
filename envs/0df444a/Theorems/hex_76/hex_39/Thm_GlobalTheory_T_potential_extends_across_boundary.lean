-- Prove2me | Theorems.hex_76.hex_39.Thm_GlobalTheory_T_potential_extends_across_boundary
-- name    : GlobalTheory.T.potential_extends_across_boundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:04.857379+00:00
-- url     : https://prove2.me/theorems/7639799e-8e71-5047-9a51-35500051a42b
-- title:
--   T: potential extends across boundary
-- statement:
--   The T construction uses the potential extends across boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialExtendsAcrossBoundaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialExtendsAcrossBoundaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ad.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundaryStatement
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

theorem GlobalTheory.T.potential_extends_across_boundary : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (P : LocPot X) {m : ℕ} (D : Fin m → Set X), IsOpen (⋃ i, D i)ᶜ → IsPotentialOn A (⋃ i, D i)ᶜ P → (∀ x : X, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0) → (∀ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ P z w ∧ formAt ψ P z w ≤ C * modelAt σ z w) → maMeasure A (fun _ => P) (⋃ i, D i)ᶜ < ⊤ := by sorry
