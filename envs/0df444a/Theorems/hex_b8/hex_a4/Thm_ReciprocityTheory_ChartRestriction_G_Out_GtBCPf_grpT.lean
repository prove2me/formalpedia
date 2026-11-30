-- Prove2me | Theorems.hex_b8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_grpT
-- name    : ReciprocityTheory.ChartRestriction.G.Out.GtBCPf.grpT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T15:42:49.076158+00:00
-- url     : https://prove2.me/theorems/b8a46285-98cf-55a7-86ce-a423c32010e5
-- title:
--   Gt BCPf: grp T
-- statement:
--   The Gt BCPf construction uses the grp T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/BaseChangeKernels/IBIsKernel.lean#L35-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/BaseChangeKernels/IBIsKernel.lean#L35-L79

import Definitions.hex_32.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_PullbackSquarePartialSum
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Theorems.hex_32.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_grpT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
open Semi Geo.Tor PullGtPf
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (X : Type) [AddCommGroup X]

theorem ReciprocityTheory.ChartRestriction.G.Out.GtBCPf.grpT : IsGrpPullback (splitTorus S' X) (splitTorus S X) f (hT f X) := by sorry
