-- Prove2me | Theorems.hex_53.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_hessC_congr_c5b4a3c85186
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_hessC_congr_c5b4a3c85186
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:05.355881+00:00
-- url     : https://prove2.me/theorems/5314489a-e5e7-5b17-9bee-eaa62d8350c2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral hess C congr c5b4a3c85186: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral hess
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral hess C congr c5b4a3c85186 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral hess C congr c5b4a3c85186 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L20-L23

import Mathlib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_81.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegreeIntegral
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_89.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionDegreeIntegral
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionDegreeIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_hessC_congr_c5b4a3c85186 {n : ℕ} {φ ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    ReciprocityTheory.AnForm.hessC φ z = ReciprocityTheory.AnForm.hessC ψ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionDegreeIntegral».«hessC_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_hessC_congr_c5b4a3c85186
