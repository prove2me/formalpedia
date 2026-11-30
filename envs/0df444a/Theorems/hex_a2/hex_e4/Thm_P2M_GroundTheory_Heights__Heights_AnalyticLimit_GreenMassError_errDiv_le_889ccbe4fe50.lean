-- Prove2me | Theorems.hex_a2.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:43.028973+00:00
-- url     : https://prove2.me/theorems/a2e44c27-167f-5657-9373-fa804ec4228f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err Div le 889ccbe4fe50: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err Div le 889ccbe4fe50
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err Div le 889ccbe4fe50 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err Div le 889ccbe4fe50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L240-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L240-L313

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50 [CompactSpace W] [T2Space W] (S : UIData D W) (a : ℕ) (ha : a < D + 1)
    {t₀ t : ℝ} (ht : 0 < t) (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) :
    S.errDiv a ha t₀ t ≤ ∑ k, (S.mult k : ℝ) * (nearBound S.C t₀ *
      mInt (S.B k) (restrictForms (S.comp k) (restForms S.Om.pot S.th a)) (fun _ => 1) +
        |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1) / ell t₀))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«errDiv_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50
