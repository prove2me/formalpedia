-- Prove2me | Theorems.hex_5b.hex_48.Thm_GlobalTheory_CountableFibres_exists_independent_ratios
-- name    : GlobalTheory.CountableFibres.exists_independent_ratios
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T12:02:47.868601+00:00
-- url     : https://prove2.me/theorems/5b48fcde-5306-569e-9af8-9a50668615d2
-- title:
--   Countable Fibres: exists independent ratios
-- statement:
--   The Countable Fibres construction uses the exists independent ratios property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MvPolynomialEqZeroOfEventually.lean#L201-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MvPolynomialEqZeroOfEventually.lean#L201-L294

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MvPolynomialEqZeroOfEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CountableFibres
open Filter Topology

theorem GlobalTheory.CountableFibres.exists_independent_ratios :
    ∀ (d : ℕ) (I : Type) [Finite I] (B : Set (Fin d → ℂ)) (θ : (Fin d → ℂ) → I → ℂ), IsOpen B →
      IsPreconnected B → B.Nonempty → (∀ a, DifferentiableOn ℂ (fun z => θ z a) B) →
      (∀ z ∈ B, θ z ≠ 0 ∧ {z' ∈ B | ∃ c : ℂ, θ z' = c • θ z}.Countable) →
      ∃ (a₀ : I) (a : Fin d → I), (∃ z ∈ B, θ z a₀ ≠ 0) ∧ ∀ F : MvPolynomial (Fin d) ℂ,
        (∀ z ∈ B, θ z a₀ ≠ 0 → MvPolynomial.eval (fun i => θ z (a i) / θ z a₀) F = 0) → F = 0 := by sorry
