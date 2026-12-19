-- Prove2me | Theorems.hex_ad.hex_9f.Thm_UpperTheory_V_Z_Bc_wbc_of_cbcc
-- name    : UpperTheory.V.Z.Bc.wbc_of_cbcc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:01:35.36205+00:00
-- url     : https://prove2.me/theorems/ad9fad5a-6852-5aaa-a1ee-deaebb30f73a
-- title:
--   Bc: wbc of cbcc
-- statement:
--   The Bc construction uses the wbc of cbcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/CbcCOfCbcc.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/CbcCOfCbcc.lean#L7-L13

import Definitions.hex_d4.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_NotRealComplex
import Definitions.hex_a0.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_ComplexBaseChangeOfLiterature
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_66.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CbcCOfCbcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField

theorem UpperTheory.V.Z.Bc.wbc_of_cbcc (h : UpperTheory.V.Z.Bc.CBCc) : PositivityTheory.Pf1.CLGD.K.WBC := by sorry
