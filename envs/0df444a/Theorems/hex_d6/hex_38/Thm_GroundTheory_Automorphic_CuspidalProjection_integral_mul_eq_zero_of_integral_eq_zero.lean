-- Prove2me | Theorems.hex_d6.hex_38.Thm_GroundTheory_Automorphic_CuspidalProjection_integral_mul_eq_zero_of_integral_eq_zero
-- name    : GroundTheory.Automorphic.CuspidalProjection.integral_mul_eq_zero_of_integral_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:47:40.453515+00:00
-- url     : https://prove2.me/theorems/d6389086-ad5d-5930-a74e-cb949d65c3c8
-- title:
--   Cuspidal Projection: integral mul eq zero of integral eq zero
-- statement:
--   The Cuspidal Projection construction uses the integral mul eq zero of integral eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L101-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L101-L201

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
variable {ν : Measure B}
variable {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.CuspidalProjection.integral_mul_eq_zero_of_integral_eq_zero [ν.IsAddLeftInvariant] [SFinite ν]
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] (hu : IsProperHom u) {h : G → ℂ}
    (hh : Continuous h) (hhc : HasCompactSupport h) {ψ : G → ℂ} (hψm : AEStronglyMeasurable ψ μ)
    (hψi : IntegrableOn ψ (tsupport h) μ) (hψu : ∀ b z, ψ (u b * z) = ψ z)
    (h0 : ∀ z, ∫ b, h (u b * z) ∂ν = 0) :
    ∫ z, h z * ψ z ∂μ = 0 := by sorry
