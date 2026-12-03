-- Prove2me | Theorems.hex_4d.hex_52.Thm_GlobalTheory_T_poincare_metric_local_bound
-- name    : GlobalTheory.T.poincare_metric_local_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:38.741239+00:00
-- url     : https://prove2.me/theorems/4d526cd8-2e38-4440-82d4-809bf0979d79
-- title:
--   T: poincare metric local bound
-- statement:
--   The T construction uses the poincare metric local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricLocalBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricLocalBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBound
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBoundStatement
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

theorem GlobalTheory.T.poincare_metric_local_bound : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsPotential A K → IsPosPot A K → IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ c : ℝ, 0 < c → TwoSided A K L s D c → ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w, C⁻¹ * modelAt σ z w ≤ formAt ψ (poincarePot K L s c) z w ∧ formAt ψ (poincarePot K L s c) z w ≤ C * modelAt σ z w := by sorry
