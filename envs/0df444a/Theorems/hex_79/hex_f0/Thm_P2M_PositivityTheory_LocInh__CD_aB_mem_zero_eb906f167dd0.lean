-- Prove2me | Theorems.hex_79.hex_f0.Thm_P2M_PositivityTheory_LocInh__CD_aB_mem_zero_eb906f167dd0
-- name    : P2M_PositivityTheory_LocInh__CD_aB_mem_zero_eb906f167dd0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:49.059266+00:00
-- url     : https://prove2.me/theorems/79f0952b-736f-544c-ac41-db0686dc5ae4
-- title:
--   P2 M Positivity Theory Loc Inh  CD a B mem zero eb906f167dd0: P2 M Positivity Theory Loc Inh  CD a B mem zero eb906f167dd0
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD a B mem zero eb906f167dd0 construction uses the P2 M Positivity Theory Loc Inh  CD a B mem zero eb906f167dd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L105-L107

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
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

theorem P2M_PositivityTheory_LocInh__CD_aB_mem_zero_eb906f167dd0 (a : Ainf l) : ιCD l (Per6.aB l a) ∈ Per6.FilD l 0 := by sorry

alias «PositivityTheory».«LocInh».«ιCD_aB_mem_zero» := P2M_PositivityTheory_LocInh__CD_aB_mem_zero_eb906f167dd0
