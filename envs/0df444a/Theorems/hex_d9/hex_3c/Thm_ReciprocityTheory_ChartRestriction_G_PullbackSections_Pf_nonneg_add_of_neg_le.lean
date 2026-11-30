-- Prove2me | Theorems.hex_d9.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_nonneg_add_of_neg_le
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.nonneg_add_of_neg_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:06:57.289138+00:00
-- url     : https://prove2.me/theorems/d93c230a-19e0-5795-b67f-7bb6bf5e5cd3
-- title:
--   Pf: nonneg add of neg le
-- statement:
--   The Pf construction uses the nonneg add of neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L9-L16

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_58.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightAssemblyClause
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.nonneg_add_of_neg_le (c : ℝ) (x : EReal) (h : ((-c : ℝ) : EReal) ≤ x) : 0 ≤ (c : EReal) + x := by sorry
