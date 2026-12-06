-- Prove2me | Theorems.hex_87.hex_56.Thm_PositivityTheory_LocInh_ainfMap_injective
-- name    : PositivityTheory.LocInh.ainfMap_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:57:59.236091+00:00
-- url     : https://prove2.me/theorems/8756303c-42cf-5778-a68a-d1157d3455e8
-- title:
--   Loc Inh: ainf Map injective
-- statement:
--   The Loc Inh construction uses the ainf Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L84-L85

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

theorem PositivityTheory.LocInh.ainfMap_injective : Function.Injective (Per6.ainfMap l) := by sorry
