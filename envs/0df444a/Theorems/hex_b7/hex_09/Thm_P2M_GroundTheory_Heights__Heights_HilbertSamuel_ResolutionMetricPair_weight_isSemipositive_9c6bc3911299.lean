-- Prove2me | Theorems.hex_b7.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_weight_isSemipositive_9c6bc3911299
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_weight_isSemipositive_9c6bc3911299
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:25.681302+00:00
-- url     : https://prove2.me/theorems/b7095057-a0b6-561e-90f9-dc6462765aef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Metric Pair weight is Semipositive 9c6bc3911299: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Metric Pair weight is Semip
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Metric Pair weight is Semipositive 9c6bc3911299 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Metric Pair weight is Semipositive 9c6bc3911299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionMetricPair.lean#L245-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionMetricPair.lean#L245-L265

import Mathlib
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Definitions.hex_ec.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionMetricPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMetricPair
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ)
variable {r : ℕ} (pt : Fin r → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_weight_isSemipositive_9c6bc3911299 (m : ConeMetric ℂ (Ix κ)) (hm : IsSmoothMetric m) (P0 : Ideal (MRing (GlobalTheory κ)))
    (hP0 : P0 ≤ coordIdeal ℤ d.x) (hsp : IsSemipositiveRel P0 (coordIdeal ℤ d.x) (HermLine.ofCone m)) :
    (weight d pt hcov m hm).IsSemipositive := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionMetricPair».«weight_isSemipositive» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_weight_isSemipositive_9c6bc3911299
