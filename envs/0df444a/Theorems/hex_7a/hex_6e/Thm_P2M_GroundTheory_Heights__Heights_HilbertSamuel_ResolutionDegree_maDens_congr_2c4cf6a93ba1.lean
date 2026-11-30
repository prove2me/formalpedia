-- Prove2me | Theorems.hex_7a.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_maDens_congr_2c4cf6a93ba1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_maDens_congr_2c4cf6a93ba1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:08.413691+00:00
-- url     : https://prove2.me/theorems/7a6ebbb5-3471-589d-81d6-07f99e413a79
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree ma Dens congr 2c4cf6a93ba1: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree ma Dens congr 2c4cf6a93ba1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree ma Dens congr 2c4cf6a93ba1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree ma Dens congr 2c4cf6a93ba1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L24-L29

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
import Theorems.hex_08.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDens_congr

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_maDens_congr_2c4cf6a93ba1 {n : ℕ} {φ ψ : Fin n → (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (h : ∀ i, φ i =ᶠ[𝓝 z] ψ i) :
    ReciprocityTheory.AnForm.maDens φ z = ReciprocityTheory.AnForm.maDens ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«maDens_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_maDens_congr_2c4cf6a93ba1
