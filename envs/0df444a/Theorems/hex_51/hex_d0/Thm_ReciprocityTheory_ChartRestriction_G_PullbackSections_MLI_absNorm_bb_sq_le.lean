-- Prove2me | Theorems.hex_51.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_absNorm_bb_sq_le
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.absNorm_bb_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:46.112799+00:00
-- url     : https://prove2.me/theorems/51d0da04-5552-5ee9-a6b8-d12cc12646a6
-- title:
--   MLI: abs Norm bb sq le
-- statement:
--   The MLI construction uses the abs Norm bb sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L62-L78

import Definitions.hex_32.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ModelLat
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open scoped Pointwise

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.absNorm_bb_sq_le (D : D7) : Ideal.absNorm D.host.𝔟 ^ 2 ≤ (discr D.host.E).natAbs := by sorry
