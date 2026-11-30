-- Prove2me | Theorems.hex_6c.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_pullFS_67bc6fcaba8a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_pullFS_67bc6fcaba8a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:07:08.809177+00:00
-- url     : https://prove2.me/theorems/6c8d7a48-7def-4c09-b68a-76dd18f8173e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree mass pull FS 67bc6fcaba8a: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree mass pull FS 67bc6fcaba8a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree mass pull FS 67bc6fcaba8a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree mass pull FS 67bc6fcaba8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L88-L108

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_pullFS_67bc6fcaba8a (hPM : ProjFSMass.Statement) (d : HSMDatum D Ω κ) {e : Fin (D + 1) → Ix κ}
    {m₀ : ConeMetric ℂ (Ix κ)} (hfr : IsProjFrame d.x e) (h₀ : IsSmoothMetric m₀) (hFS : IsPullFS d.x e m₀) :
    mInt d.R.A (fun _ => resPot d m₀) (fun _ => 1) = (projDeg d.x e : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«mass_pullFS» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_pullFS_67bc6fcaba8a
