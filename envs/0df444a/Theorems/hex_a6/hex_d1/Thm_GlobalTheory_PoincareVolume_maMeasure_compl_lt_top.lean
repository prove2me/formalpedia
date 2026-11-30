-- Prove2me | Theorems.hex_a6.hex_d1.Thm_GlobalTheory_PoincareVolume_maMeasure_compl_lt_top
-- name    : GlobalTheory.PoincareVolume.maMeasure_compl_lt_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:38.621131+00:00
-- url     : https://prove2.me/theorems/a6d16465-8e02-5f94-bc05-c668987122e6
-- title:
--   Poincare Volume: ma Measure compl lt top
-- statement:
--   The Poincare Volume construction uses the ma Measure compl lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialExtendsAcrossBoundary.lean#L15-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialExtendsAcrossBoundary.lean#L15-L128

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFiniteStatement
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpenStatement
import Definitions.hex_7c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereLocalIntegralStatement
import Definitions.hex_d4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBoundStatement
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDiscStatement
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFiniteStatement
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PoincareVolume
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff

theorem GlobalTheory.PoincareVolume.maMeasure_compl_lt_top : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (P : LocPot X) {m : ℕ} (D : Fin m → Set X), IsOpen (⋃ i, D i)ᶜ → IsPotentialOn A (⋃ i, D i)ᶜ P → (∀ x : X, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0) → (∀ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ P z w ∧ formAt ψ P z w ≤ C * modelAt σ z w) → maMeasure A (fun _ => P) (⋃ i, D i)ᶜ < ⊤ := by sorry
