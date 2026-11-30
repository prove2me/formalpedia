-- Prove2me | Theorems.hex_50.hex_24.Thm_GlobalTheory_BoundarySmooth_boundary_isClosed_and_smoothOn
-- name    : GlobalTheory.BoundarySmooth.boundary_isClosed_and_smoothOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:30.344849+00:00
-- url     : https://prove2.me/theorems/50244ac8-385a-4688-9e4c-ffe0a8e8cb36
-- title:
--   Boundary Smooth: boundary is Closed and smooth On
-- statement:
--   The Boundary Smooth construction uses the boundary is Closed and smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L59-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L59-L93

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.BoundarySmooth.boundary_isClosed_and_smoothOn :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1) →
    IsClosed (boundary σ) ∧ A.SmoothOn (boundary σ)ᶜ (fun y => pFun Λ σ c y / 2) := by sorry
