-- Prove2me | Theorems.hex_6c.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ratio_smooth_62e22f4a5cbf
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ratio_smooth_62e22f4a5cbf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:37.804058+00:00
-- url     : https://prove2.me/theorems/6cedfe73-0499-5ff6-8e65-3f3681b4f2bd
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ratio smooth 62e22f4a5cbf: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ratio smooth 62e22f4a5cbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ratio smooth 62e22f4a5cbf construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope ratio smooth 62e22f4a5cbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L110-L112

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ratio_smooth_62e22f4a5cbf {A A' : HermLine ι} (ha : A'.a = A.a) (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A') :
    IsSmoothHerm (ratio A A' ha) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«ratio_smooth» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ratio_smooth_62e22f4a5cbf
