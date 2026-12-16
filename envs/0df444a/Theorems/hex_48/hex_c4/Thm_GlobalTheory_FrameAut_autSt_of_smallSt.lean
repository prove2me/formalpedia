-- Prove2me | Theorems.hex_48.hex_c4.Thm_GlobalTheory_FrameAut_autSt_of_smallSt
-- name    : GlobalTheory.FrameAut.autSt_of_smallSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:54:14.734811+00:00
-- url     : https://prove2.me/theorems/48c4c581-2e80-592b-95c2-caca96ef6f8c
-- title:
--   Frame Aut: aut St of small St
-- statement:
--   The Frame Aut construction uses the aut St of small St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallEstimateImpliesFrameAutomorphy.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallEstimateImpliesFrameAutomorphy.lean#L5-L6

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_28.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponentStatement
import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.FrameAut.autSt_of_smallSt : GlobalTheory.ExpTie.SmallSt → GlobalTheory.FrameAut.AutSt := by sorry
