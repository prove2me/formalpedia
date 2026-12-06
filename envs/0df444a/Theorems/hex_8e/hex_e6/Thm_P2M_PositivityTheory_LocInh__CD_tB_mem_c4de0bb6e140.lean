-- Prove2me | Theorems.hex_8e.hex_e6.Thm_P2M_PositivityTheory_LocInh__CD_tB_mem_c4de0bb6e140
-- name    : P2M_PositivityTheory_LocInh__CD_tB_mem_c4de0bb6e140
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:43.101586+00:00
-- url     : https://prove2.me/theorems/8ee64abc-0e6b-5bb1-9f6e-07242038aeb6
-- title:
--   P2 M Positivity Theory Loc Inh  CD t B mem c4de0bb6e140: P2 M Positivity Theory Loc Inh  CD t B mem c4de0bb6e140
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD t B mem c4de0bb6e140 construction uses the P2 M Positivity Theory Loc Inh  CD t B mem c4de0bb6e140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L93-L97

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

theorem P2M_PositivityTheory_LocInh__CD_tB_mem_c4de0bb6e140 : ιCD l (tB l) ∈ Per6.FilD l 1 := by sorry

alias «PositivityTheory».«LocInh».«ιCD_tB_mem» := P2M_PositivityTheory_LocInh__CD_tB_mem_c4de0bb6e140
