-- Prove2me | Theorems.hex_60.hex_5e.Thm_PositivityTheory_LocInh_actC_norm
-- name    : PositivityTheory.LocInh.actC_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:47.085198+00:00
-- url     : https://prove2.me/theorems/605e4d36-1dd6-5e56-ba7d-9f79db2d7d37
-- title:
--   Loc Inh: act C norm
-- statement:
--   The Loc Inh construction uses the act C norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L15-L16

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

theorem PositivityTheory.LocInh.actC_norm (g : GQ l) (y : ℂ_[l]) : ‖actC l g y‖ = ‖y‖ := by sorry
