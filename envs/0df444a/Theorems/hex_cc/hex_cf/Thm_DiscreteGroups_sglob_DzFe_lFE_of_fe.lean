-- Prove2me | Theorems.hex_cc.hex_cf.Thm_DiscreteGroups_sglob_DzFe_lFE_of_fe
-- name    : DiscreteGroups.sglob.DzFe.lFE_of_fe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:41.442952+00:00
-- url     : https://prove2.me/theorems/cccf22b7-19a1-550a-83a4-0f24b0215877
-- title:
--   Dz Fe: l FE of fe
-- statement:
--   The Dz Fe construction uses the l FE of fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeIter.lean#L11-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeIter.lean#L11-L69

import Mathlib
import Definitions.hex_d4.hex_fc.Def_Development_DiscreteGroups_GlobalIrreducibility_RowFixConj
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_de.hex_80.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL GlobalTheory.LocLanglands Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe

theorem DiscreteGroups.sglob.DzFe.lFE_of_fe : FunctionalEquationAtIndex → DzType.LFE := by sorry
