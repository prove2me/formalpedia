-- Prove2me | Theorems.hex_98.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_supCMul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.supCMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:07:55.329263+00:00
-- url     : https://prove2.me/theorems/9874c1ab-8416-590d-a057-313cc88a766c
-- title:
--   Pullback Sections: sup CMul
-- statement:
--   The Pullback Sections construction uses the sup CMul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L45-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SubMulPf.lean#L45-L73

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.supCMul : SupCMulSt := by sorry
