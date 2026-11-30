-- Prove2me | Theorems.hex_a7.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_zero_g_a6c3a8a28175
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_zero_g_a6c3a8a28175
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:40:15.013367+00:00
-- url     : https://prove2.me/theorems/a7b57b91-d5f2-4644-b29b-6bbad7093afe
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral zero g a6c3a8a28175: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral zero g a6c3a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral zero g a6c3a8a28175 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral zero g a6c3a8a28175 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L33-L37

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_zero_g_a6c3a8a28175 (P : Ideal (MRing ι)) {e : ℕ} (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral P φ (fun _ => (0 : ℝ)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«ptsIntegral_zero_g» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_zero_g_a6c3a8a28175
