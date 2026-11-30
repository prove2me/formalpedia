-- Prove2me | Theorems.hex_a4.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatB_herm_single
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.herm_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:06:59.874159+00:00
-- url     : https://prove2.me/theorems/a4e9902d-e8d6-570d-825e-2da68f8d473b
-- title:
--   Pf Model Lat B: herm single
-- statement:
--   The Pf Model Lat B construction uses the herm single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelLatB.lean#L64-L73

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB.herm_single (D : D7) (G : Matrix (Fin r) (Fin r) D.host.E) (w : Fin r → D.host.E) (i : Fin r) :
    herm G w (Pi.single i 1) = Matrix.vecMul w G i := by sorry
