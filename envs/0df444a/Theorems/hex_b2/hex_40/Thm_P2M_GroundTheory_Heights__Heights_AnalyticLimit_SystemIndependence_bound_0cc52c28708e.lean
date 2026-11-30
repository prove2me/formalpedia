-- Prove2me | Theorems.hex_b2.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:15:46.99222+00:00
-- url     : https://prove2.me/theorems/b240a19e-e295-5064-8b26-9468843d561e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Independence bound 0cc52c28708e: P2 M Ground Theory Heights  Heights Analytic Limit System Independence bound 0cc52c28708e
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Independence bound 0cc52c28708e construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Independence bound 0cc52c28708e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L101-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L101-L221

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e (hN : DivisorNull.Statement) (hE : ProductBounds.Statement)
    {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (R R' : RegChartData A) (S : System R) (S' : System R') (g : X → ℝ) (B : ℝ)
    (hYo : R'.Yo = R.Yo) (hg : A.Smooth g) (hφ : ∀ x ∈ R.Yo, R.φ x = R'.φ x + g x)
    (hr : ∀ x ∈ R.Yo, |R.r x - R'.r x| ≤ B) (Om : KaehlerForm A) (C₁ : ℝ)
    (th : ℝ → Fin D → LocPot X) (u : ℝ → Fin D → X → ℝ)
    (hT : ∀ t, 0 < t → ∀ i, IsSmoothPotForm A R.Yo R.r Om C₁ (th t i) (u t i)) :
    ∃ V CE K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → S.ell₀ ≤ ell t → S'.ell₀ ≤ ell t → 1 ≤ ell t →
      Real.exp 1 + B ≤ ell t →
      |mInt A (fun i => potForm (th t i) (u t i)) (fun x => S.ph t x - S'.ph t x - g x)| ≤
        (2 * t ^ (1 / 3 : ℝ) + errE |S.C| t + errE |S'.C| t) * V +
          K * (CE * Real.log (ell t - B) ^ (D + 1) / (ell t - B)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemIndependence».«bound» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e
