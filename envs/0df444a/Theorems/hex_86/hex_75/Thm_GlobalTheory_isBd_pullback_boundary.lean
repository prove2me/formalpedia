-- Prove2me | Theorems.hex_86.hex_75.Thm_GlobalTheory_isBd_pullback_boundary
-- name    : GlobalTheory.isBd_pullback_boundary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:21.061482+00:00
-- url     : https://prove2.me/theorems/8675c2f5-fa17-534e-a898-091483dfb1a4
-- title:
--   Global Theory: is Bd pullback boundary
-- statement:
--   The Global Theory construction uses the is Bd pullback boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L68-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L68-L109

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff
noncomputable section
open GlobalTheory
open GlobalTheory.ProdSecPot

theorem GlobalTheory.isBd_pullback_boundary : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ), (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1) → ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y) (μ : Y → X), HoloMap B A μ → (∀ i, interior {y | σ i (μ y) (μ y) = 0} = ∅) → ∀ Om : LocPot Y, IsPotential B Om → IsPosPot B Om → GlobalTheory.Mean4O.IsBd B (μ ⁻¹' boundary σ) (fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y)) Om := by sorry
