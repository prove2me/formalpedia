-- Prove2me | Theorems.hex_4f.hex_1f.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___8fbe507c2a74
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___8fbe507c2a74
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:37:52.344996+00:00
-- url     : https://prove2.me/theorems/4f1fa769-65d9-5cf7-9010-bd0e3d26ceb6
-- title:
--   P2 M Positivity Theory Rg Sw Abs St Loc Op A continuous to Blocks   8fbe507c2a74: P2 M Positivity Theory Rg Sw Abs St Loc Op A continuous to Blocks   8fbe507c2a74
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St Loc Op A continuous to Blocks   8fbe507c2a74 construction uses the P2 M Positivity Theory Rg Sw Abs St Loc Op A continuous to Blocks   8fbe507c2a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpB.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpB.lean#L18-L18

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___8fbe507c2a74 : Continuous (fun M : M2 n => M.toBlocks₂₁) := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«LocOpA».«continuous_toBlocks₂₁» := P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___8fbe507c2a74
