-- Prove2me | Theorems.hex_7b.hex_53.Thm_P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_28fe0dff79a709f5
-- name    : P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_28fe0dff79a709f5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:05:54.856021+00:00
-- url     : https://prove2.me/theorems/7b534548-ce3b-5d40-8698-c963a71eca28
-- title:
--   P2 M RH Positivity Theory Rg Sw Abs St m R mul 28fe0dff79a709f5: P2 M RH Positivity Theory Rg Sw Abs St m R mul 28fe0dff79a709f5
-- statement:
--   The P2 M RH Positivity Theory Rg Sw Abs St m R mul 28fe0dff79a709f5 construction uses the P2 M RH Positivity Theory Rg Sw Abs St m R mul 28fe0dff79a709f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousOnTwistedSectionCompact.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousOnTwistedSectionCompact.lean#L18-L18

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_33.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousOnTwistedSectionCompact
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_28fe0dff79a709f5 {n : ℕ} (a b : GR n) : mR (a * b) = mR a * mR b := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«mR_mul» := P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_28fe0dff79a709f5
