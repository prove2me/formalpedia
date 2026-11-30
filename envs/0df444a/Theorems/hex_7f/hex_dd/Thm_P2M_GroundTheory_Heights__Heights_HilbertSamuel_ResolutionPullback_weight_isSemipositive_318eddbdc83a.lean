-- Prove2me | Theorems.hex_7f.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_weight_isSemipositive_318eddbdc83a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_weight_isSemipositive_318eddbdc83a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:20.937325+00:00
-- url     : https://prove2.me/theorems/7fddce1f-29bd-5e60-a218-8667b025bcb2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback weight is Semipositive 318eddbdc83a: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback weight is Semipositiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback weight is Semipositive 318eddbdc83a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback weight is Semipositive 318eddbdc83a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L260-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L260-L277

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {m : ℕ} (pt : Fin m → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_weight_isSemipositive_318eddbdc83a : (weight d pt hcov).IsSemipositive := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«weight_isSemipositive» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_weight_isSemipositive_318eddbdc83a
