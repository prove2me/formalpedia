-- Prove2me | Theorems.hex_83.hex_1b.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_cont_KR_mul__889004d03d7a
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_cont_KR_mul__889004d03d7a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:02:18.265405+00:00
-- url     : https://prove2.me/theorems/831be8e7-2f4b-521b-b506-0b5f5339d4e9
-- title:
--   P2 M Positivity Theory Rg Sw Abs St cont KR mul  889004d03d7a: P2 M Positivity Theory Rg Sw Abs St cont KR mul  889004d03d7a
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St cont KR mul  889004d03d7a construction uses the P2 M Positivity Theory Rg Sw Abs St cont KR mul  889004d03d7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousOnTwistedSectionCompact.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousOnTwistedSectionCompact.lean#L15-L16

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

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_cont_KR_mul__889004d03d7a (n : ℕ) (k1 : GR n) : Continuous (fun k : KR n => (k : GR n) * k1) := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«cont_KR_mul'» := P2M_PositivityTheory_Rg_Sw_AbsSt_cont_KR_mul__889004d03d7a
