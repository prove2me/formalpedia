-- Prove2me | Theorems.hex_5e.hex_03.Thm_DiscreteGroups_T1_G_rGrowthPiJ_of
-- name    : DiscreteGroups.T1.G.rGrowthPiJ_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:08:46.104228+00:00
-- url     : https://prove2.me/theorems/5e03c583-6687-50c5-b0a5-801e842f50b7
-- title:
--   G: r Growth Pi J of
-- statement:
--   The G construction uses the r Growth Pi J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/RGrowthJ.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/RGrowthJ.lean#L11-L12

import Definitions.hex_ef.hex_c6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CutTailC
import Definitions.hex_51.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
import Definitions.hex_d3.hex_a8.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_DomOneMeasure
import Definitions.hex_38.hex_b0.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_RGrowthJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G

theorem DiscreteGroups.T1.G.rGrowthPiJ_of (hU : PiVecEx → PiInv → UncutHalf) (hT : PiVecEx → PiInv → CutTail2) : RGrowthPiJ := by sorry
