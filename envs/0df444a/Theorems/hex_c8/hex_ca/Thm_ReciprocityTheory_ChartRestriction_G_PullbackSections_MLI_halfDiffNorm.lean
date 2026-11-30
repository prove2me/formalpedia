-- Prove2me | Theorems.hex_c8.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_halfDiffNorm
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.halfDiffNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:56.606454+00:00
-- url     : https://prove2.me/theorems/c8cafd75-ad90-5a10-9187-7327dcd9ad5d
-- title:
--   MLI: half Diff Norm
-- statement:
--   The MLI construction uses the half Diff Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L18-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatIn.lean#L18-L54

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.halfDiffNorm : HalfDiffNormSt := by sorry
