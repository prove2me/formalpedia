-- Prove2me | Theorems.hex_82.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_xi_mem_Dinv
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.xi_mem_Dinv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:00:03.984052+00:00
-- url     : https://prove2.me/theorems/82b67ecd-2aec-5bb8-b02d-1bd4c42adeac
-- title:
--   Pf Model Lat A: xi mem Dinv
-- statement:
--   The Pf Model Lat A construction uses the xi mem Dinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L115-L118

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.xi_mem_Dinv (hP : FactPrincipalDatum) (D : D7) {a w : D.host.E} (ha : a ∈ D.host.AA)
    (hw : w ∈ D.host.AAbar) : D.host.xi0 * (a * w) ∈ Dinv D := by sorry
