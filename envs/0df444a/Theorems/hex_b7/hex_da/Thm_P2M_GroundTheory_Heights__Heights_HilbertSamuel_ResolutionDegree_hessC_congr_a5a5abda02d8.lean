-- Prove2me | Theorems.hex_b7.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_hessC_congr_a5a5abda02d8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_hessC_congr_a5a5abda02d8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:10.747869+00:00
-- url     : https://prove2.me/theorems/b7dad47a-a827-5e35-871d-94a4404e9725
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree hess C congr a5a5abda02d8: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree hess C congr a5a5abda02d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree hess C congr a5a5abda02d8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Degree hess C congr a5a5abda02d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionDegree.lean#L19-L22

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_hessC_congr_a5a5abda02d8 {n : ℕ} {φ ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    ReciprocityTheory.AnForm.hessC φ z = ReciprocityTheory.AnForm.hessC ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionDegree».«hessC_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_hessC_congr_a5a5abda02d8
