-- Prove2me | Theorems.hex_76.hex_f7.Thm_PositivityTheory_Pf1_CLGD_K_LKW_wbc_of
-- name    : PositivityTheory.Pf1.CLGD.K.LKW.wbc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:23.597784+00:00
-- url     : https://prove2.me/theorems/76f7be9d-e37f-515d-ac8c-1250fb12fd5c
-- title:
--   LKW: wbc of
-- statement:
--   The LKW construction uses the wbc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/NotRealComplex.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/NotRealComplex.lean#L16-L22

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_bc.hex_e1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChangeLifts_SplitLift
import Definitions.hex_d4.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_NotRealComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.LKW

theorem PositivityTheory.Pf1.CLGD.K.LKW.wbc_of (h : UpperTheory.CBC.LitCBC2) : WBC := by sorry
