-- Prove2me | Theorems.hex_4e.hex_0b.Thm_P2M_PositivityTheory_LocInh__CD_tB_not_mem_897304edf64a
-- name    : P2M_PositivityTheory_LocInh__CD_tB_not_mem_897304edf64a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:46.755947+00:00
-- url     : https://prove2.me/theorems/4e0b7ec4-5314-51df-9f9a-4b299778ade0
-- title:
--   P2 M Positivity Theory Loc Inh  CD t B not mem 897304edf64a: P2 M Positivity Theory Loc Inh  CD t B not mem 897304edf64a
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD t B not mem 897304edf64a construction uses the P2 M Positivity Theory Loc Inh  CD t B not mem 897304edf64a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L99-L104

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__CD_tB_not_mem_897304edf64a : ιCD l (tB l) ∉ Per6.FilD l 2 := by sorry

alias «PositivityTheory».«LocInh».«ιCD_tB_not_mem» := P2M_PositivityTheory_LocInh__CD_tB_not_mem_897304edf64a
