-- Prove2me | Theorems.hex_b3.hex_a9.Thm_P2M_PositivityTheory_LocInh__CD_aB_mem_one_6f77d0a1ad2d
-- name    : P2M_PositivityTheory_LocInh__CD_aB_mem_one_6f77d0a1ad2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:47.964811+00:00
-- url     : https://prove2.me/theorems/b3a95926-a7f0-5db8-bbe8-4eb23c07ae64
-- title:
--   P2 M Positivity Theory Loc Inh  CD a B mem one 6f77d0a1ad2d: P2 M Positivity Theory Loc Inh  CD a B mem one 6f77d0a1ad2d
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD a B mem one 6f77d0a1ad2d construction uses the P2 M Positivity Theory Loc Inh  CD a B mem one 6f77d0a1ad2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L120-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L120-L147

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

theorem P2M_PositivityTheory_LocInh__CD_aB_mem_one_6f77d0a1ad2d (a : Ainf l) : ιCD l (Per6.aB l a) ∈ Per6.FilD l 1 ↔
    ∃ b : Ainf l, a = (∑ i ∈ Finset.range l,
      (WittVector.teichmuller l ((frobeniusEquiv (OCb l) l).symm (εO l))) ^ i) * b := by sorry

alias «PositivityTheory».«LocInh».«ιCD_aB_mem_one» := P2M_PositivityTheory_LocInh__CD_aB_mem_one_6f77d0a1ad2d
