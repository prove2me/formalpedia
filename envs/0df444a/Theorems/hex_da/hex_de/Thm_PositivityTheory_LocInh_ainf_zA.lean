-- Prove2me | Theorems.hex_da.hex_de.Thm_PositivityTheory_LocInh_ainf_zA
-- name    : PositivityTheory.LocInh.ainf_zA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:00.57662+00:00
-- url     : https://prove2.me/theorems/dade41bf-9d27-5064-86c1-a1f8b5d36e75
-- title:
--   Loc Inh: ainf z A
-- statement:
--   The Loc Inh construction uses the ainf z A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L149-L155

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

theorem PositivityTheory.LocInh.ainf_zA (z : ℤ_[l]) :
    Per6.ainfMap l (Per6.zA l z) = IsPerfectoidField.padicIntToWitt l z := by sorry
