-- Prove2me | Theorems.hex_d3.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_slice_snc
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_snc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:09.527721+00:00
-- url     : https://prove2.me/theorems/d34ff179-a4b6-53b1-b58f-5961f4965dd0
-- title:
--   Restrict: slice snc
-- statement:
--   The Restrict construction uses the slice snc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L279-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L279-L396

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.Restrict.slice_snc {e : ℕ} (A : FinHolAtlas (e + 1) X) (L L' : LocPot X) (s v : X → X → ℂ)
    {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X) (Dg : Set X) (B : FinHolAtlas e Dg)
    (hB : HoloMap B A Subtype.val)
    (hch : ∀ j, ∃ (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (i : Fin (e + 1))
        (hS : ∀ y ∈ ψ.source, y ∈ Dg ↔ ψ y i = 0) (w : Dg),
        IsCompatChart A ψ ∧ B.chart j = sliceChart ψ i Dg hS w)
    (hs : IsSection A L s) (hsv : IsSNC A L' v ![1] ![Dg])
    (hsnc : IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg)) :
    IsSNC B (L.pullback Subtype.val hB.1) (fun x y => s x.1 y.1) m
      (fun k => Subtype.val ⁻¹' W k) := by sorry
