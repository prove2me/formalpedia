-- Prove2me | Theorems.hex_78.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatB_eq_zero_of_herm
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.eq_zero_of_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:07:00.376021+00:00
-- url     : https://prove2.me/theorems/788d7356-6db7-550d-b53a-c6f4c7f5ca47
-- title:
--   Pf Model Lat B: eq zero of herm
-- statement:
--   The Pf Model Lat B construction uses the eq zero of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L75-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L75-L103

import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_d2.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA FractionalIdeal
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.eq_zero_of_herm (D : D7) (X : Data D.host.E r) {w : Fin r → D.host.E}
    (hw : ∀ v ∈ X.Λ, herm X.Gm w v = 0) : w = 0 := by sorry
