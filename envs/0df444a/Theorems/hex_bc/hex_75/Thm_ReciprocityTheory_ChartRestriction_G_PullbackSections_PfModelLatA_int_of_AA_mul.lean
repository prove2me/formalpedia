-- Prove2me | Theorems.hex_bc.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_AA_mul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.int_of_AA_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:18:16.847004+00:00
-- url     : https://prove2.me/theorems/bc75846a-bd7d-5d96-a675-a88759c6bbf1
-- title:
--   Pf Model Lat A: int of AA mul
-- statement:
--   The Pf Model Lat A construction uses the int of AA mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatA.lean#L85-L89

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.int_of_AA_mul (hP : FactPrincipalDatum) (D : D7) {a b : D.host.E} (ha : a ∈ D.host.AA)
    (hb : b ∈ D.host.AA⁻¹) : ∃ c : 𝓞 D.host.E, algebraMap _ _ c = a * b := by sorry
