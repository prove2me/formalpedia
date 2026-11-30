-- Prove2me | Theorems.hex_d9.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_recSubMul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.recSubMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:21:38.713296+00:00
-- url     : https://prove2.me/theorems/d91de127-ad2a-4f70-8687-c49d084c7575
-- title:
--   Pullback Sections: rec Sub Mul
-- statement:
--   The Pullback Sections construction uses the rec Sub Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L75-L91

import Definitions.hex_5b.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SubMul
import Definitions.hex_51.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SubMulPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.recSubMul : RecSubMulSt := by sorry
