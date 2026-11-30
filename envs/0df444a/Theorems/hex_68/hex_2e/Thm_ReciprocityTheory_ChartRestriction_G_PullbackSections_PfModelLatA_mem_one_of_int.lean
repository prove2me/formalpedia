-- Prove2me | Theorems.hex_68.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_one_of_int
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.mem_one_of_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:34.107062+00:00
-- url     : https://prove2.me/theorems/682e8fce-868c-5eb6-ae06-bcae706de386
-- title:
--   Pf Model Lat A: mem one of int
-- statement:
--   The Pf Model Lat A construction uses the mem one of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L33-L35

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.mem_one_of_int (D : D7) {z : D.host.E} (hz : IsIntegral ℤ z) :
    z ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by sorry
