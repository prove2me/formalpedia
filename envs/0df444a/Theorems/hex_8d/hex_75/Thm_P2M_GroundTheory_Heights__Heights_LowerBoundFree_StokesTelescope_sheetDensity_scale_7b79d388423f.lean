-- Prove2me | Theorems.hex_8d.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_sheetDensity_scale_7b79d388423f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_sheetDensity_scale_7b79d388423f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:55.254512+00:00
-- url     : https://prove2.me/theorems/8d75a55b-f206-5d62-897f-c7d95f5f389d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope sheet Density scale 7b79d388423f: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope sheet Density scale 7b79d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope sheet Density scale 7b79d388423f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope sheet Density scale 7b79d388423f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L60-L68

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_sheetDensity_scale_7b79d388423f (P : Ideal (MRing ι)) {e : ℕ}
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (c c' : ℝ) (y : Fin e → ℂ) (w : ((k : K) → ι k) → ℂ) :
    sheetDensity P Ψ (fun j z => c * φ j z) (fun z => c' * g z) y w = c' * c ^ e * sheetDensity P Ψ φ g y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«sheetDensity_scale» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_sheetDensity_scale_7b79d388423f
