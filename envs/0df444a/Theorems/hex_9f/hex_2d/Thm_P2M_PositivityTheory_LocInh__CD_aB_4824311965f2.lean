-- Prove2me | Theorems.hex_9f.hex_2d.Thm_P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
-- name    : P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:00.184357+00:00
-- url     : https://prove2.me/theorems/9f2d4cc1-9490-517c-8001-aa97a57e644c
-- title:
--   P2 M Positivity Theory Loc Inh  CD a B 4824311965f2: P2 M Positivity Theory Loc Inh  CD a B 4824311965f2
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD a B 4824311965f2 construction uses the P2 M Positivity Theory Loc Inh  CD a B 4824311965f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L65-L68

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

theorem P2M_PositivityTheory_LocInh__CD_aB_4824311965f2 (a : Ainf l) :
    ιCD l (Per6.aB l a) = algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.aD l a) := by sorry

alias «PositivityTheory».«LocInh».«ιCD_aB» := P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
