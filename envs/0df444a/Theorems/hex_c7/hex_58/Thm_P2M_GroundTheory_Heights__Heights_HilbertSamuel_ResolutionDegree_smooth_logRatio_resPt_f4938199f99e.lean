-- Prove2me | Theorems.hex_c7.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:09.617045+00:00
-- url     : https://prove2.me/theorems/c758c437-422d-5ff0-a4f4-882f73643b40
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree smooth log Ratio res Pt f4938199f99e: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree smooth log Ratio res Pt
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree smooth log Ratio res Pt f4938199f99e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree smooth log Ratio res Pt f4938199f99e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L44-L59

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionDegree
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e (d : HSMDatum D Ω κ) {m₀ m₁ : ConeMetric ℂ (Ix κ)}
    (h₀ : IsSmoothMetric m₀) (h₁ : IsSmoothMetric m₁) :
    d.R.A.Smooth (fun y => logRatio m₀ m₁ (resPt d y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«smooth_logRatio_resPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_smooth_logRatio_resPt_f4938199f99e
