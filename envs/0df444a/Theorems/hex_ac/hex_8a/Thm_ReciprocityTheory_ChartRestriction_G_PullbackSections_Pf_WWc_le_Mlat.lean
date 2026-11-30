-- Prove2me | Theorems.hex_ac.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_WWc_le_Mlat
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.WWc_le_Mlat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:01.742998+00:00
-- url     : https://prove2.me/theorems/ac8af745-a0c7-5579-8bf2-9d012307c04b
-- title:
--   Pf: WWc le Mlat
-- statement:
--   The Pf construction uses the WWc le Mlat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L47-L60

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.WWc_le_Mlat {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (s : 𝓞 B.KO)
    (hs : s ≠ 0) (w : WeightFamilies.Wt D j)
    (hb : ∀ G ∈ X.thAll w, ∀ la (y : X.Pt la),
      (((-(((vAdd la (s : B.KO) : ℤ) : ℝ))) : ℝ) : EReal) ≤ X.vAt la y (X.inc w G)) :
    X.WWc s w ≤ B.Mlat j w := by sorry
