-- Prove2me | Theorems.hex_83.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_blockInd_smooth_4ff32a99a14c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_blockInd_smooth_4ff32a99a14c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:37.700661+00:00
-- url     : https://prove2.me/theorems/83ed57a3-a8d3-56c0-a31d-ee200e2612f9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope block Ind smooth 4ff32a99a14c: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope block Ind smooth 4ff32a99a14c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope block Ind smooth 4ff32a99a14c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope block Ind smooth 4ff32a99a14c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L93-L97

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_blockInd_smooth_4ff32a99a14c : IsSmoothHerm (blockInd (ι := ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«blockInd_smooth» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_blockInd_smooth_4ff32a99a14c
