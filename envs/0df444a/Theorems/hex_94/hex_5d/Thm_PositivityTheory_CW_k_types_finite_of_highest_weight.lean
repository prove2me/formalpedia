-- Prove2me | Theorems.hex_94.hex_5d.Thm_PositivityTheory_CW_k_types_finite_of_highest_weight
-- name    : PositivityTheory.CW.k_types_finite_of_highest_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:23.103859+00:00
-- url     : https://prove2.me/theorems/945dca22-f3ea-5764-b52b-ca66c856b22f
-- title:
--   CW: k types finite of highest weight
-- statement:
--   The CW construction uses the k types finite of highest weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L164-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/KTypesFiniteOfHighestWeight.lean#L164-L201

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_1e.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_KTypesFiniteOfHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary IsKHWVec IsKStableSub adjSign)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.HighestWeightKernel

theorem PositivityTheory.CW.k_types_finite_of_highest_weight (h : KStableHighestWeightVector) : KTypesBoundedFinite := by sorry
