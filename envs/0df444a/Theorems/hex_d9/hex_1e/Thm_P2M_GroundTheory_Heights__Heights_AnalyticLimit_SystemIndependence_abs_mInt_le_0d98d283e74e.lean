-- Prove2me | Theorems.hex_d9.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:11:21.761958+00:00
-- url     : https://prove2.me/theorems/d91e7d94-12f2-5b38-afc0-c0b16ffd878a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Independence abs m Int le 0d98d283e74e: P2 M Ground Theory Heights  Heights Analytic Limit System Independence abs m Int le 0d98d283e74e
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Independence abs m Int le 0d98d283e74e construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Independence abs m Int le 0d98d283e74e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L61-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L61-L85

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
open GroundTheory.Heights₂.Heights.AnalyticLimit.SystemIndependence
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (V : Set X)
    (Φ : Fin D → LocPot X) (hpot : ∀ i, IsPotential A (Φ i)) (hnn : ∀ i, FormNonneg A V (Φ i))
    (hAn : A.IsAnalyticSubset Vᶜ) (hint : interior Vᶜ = ∅) {h b : X → ℝ}
    (hh : MIntegrable A Φ h) (hb : MIntegrable A Φ b) (hle : ∀ x ∈ V, |h x| ≤ b x) :
    |mInt A Φ h| ≤ mInt A Φ b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemIndependence».«abs_mInt_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_abs_mInt_le_0d98d283e74e
