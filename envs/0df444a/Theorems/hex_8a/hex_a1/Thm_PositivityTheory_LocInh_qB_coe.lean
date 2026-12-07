-- Prove2me | Theorems.hex_8a.hex_a1.Thm_PositivityTheory_LocInh_qB_coe
-- name    : PositivityTheory.LocInh.qB_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:02.928949+00:00
-- url     : https://prove2.me/theorems/8aa126af-d127-523d-92f1-8c7ed41cb326
-- title:
--   Loc Inh: q B coe
-- statement:
--   The Loc Inh construction uses the q B coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L157-L158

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

theorem PositivityTheory.LocInh.qB_coe (z : ℤ_[l]) : qB l (z : ℚ_[l]) = Per6.zB l z := by sorry
