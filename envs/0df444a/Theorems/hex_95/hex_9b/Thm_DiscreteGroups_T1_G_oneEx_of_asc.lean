-- Prove2me | Theorems.hex_95.hex_9b.Thm_DiscreteGroups_T1_G_oneEx_of_asc
-- name    : DiscreteGroups.T1.G.oneEx_of_asc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:38:31.396871+00:00
-- url     : https://prove2.me/theorems/959be392-9669-511e-bb5a-f7dc4790f13b
-- title:
--   G: one Ex of asc
-- statement:
--   The G construction uses the one Ex of asc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ThetaFixTop.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ThetaFixTop.lean#L10-L11

import Definitions.hex_42.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixOfOfMult
import Definitions.hex_56.hex_97.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IsDiscreteOfNorm
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
import Definitions.hex_d8.hex_2b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CuspidalMultiplicityOne
import Definitions.hex_01.hex_77.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixTop
import Theorems.hex_31.hex_6f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_T1
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G

theorem DiscreteGroups.T1.G.oneEx_of_asc (hA : PositivityTheory.Rg.BcB.F.Rig.ThetaOfAsc) : PositivityTheory.Rg.BcB.Desc.OneEx := by sorry
