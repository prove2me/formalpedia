-- Prove2me | Theorems.hex_71.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_resPot_eq_6d72d01afb6b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_resPot_eq_6d72d01afb6b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:10.192136+00:00
-- url     : https://prove2.me/theorems/715028eb-81b0-564f-8cc8-924beee07a73
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int res Pot eq 6d72d01afb6b: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int res Pot eq 6d72d01afb6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int res Pot eq 6d72d01afb6b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree m Int res Pot eq 6d72d01afb6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L61-L79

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_resPot_eq_6d72d01afb6b (d : HSMDatum D Ω κ) {m₀ m₁ : ConeMetric ℂ (Ix κ)} (g : d.R.X → ℝ) :
    mInt d.R.A (fun _ => resPot d m₁) g =
      mInt d.R.A (fun _ => resPot d m₀ + LocPot.ofFun (fun y => logRatio m₀ m₁ (resPt d y))) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«mInt_resPot_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mInt_resPot_eq_6d72d01afb6b
