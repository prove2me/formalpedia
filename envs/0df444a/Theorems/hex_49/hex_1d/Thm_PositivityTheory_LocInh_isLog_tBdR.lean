-- Prove2me | Theorems.hex_49.hex_1d.Thm_PositivityTheory_LocInh_isLog_tBdR
-- name    : PositivityTheory.LocInh.isLog_tBdR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:59.916798+00:00
-- url     : https://prove2.me/theorems/491d300c-7bef-556b-a698-c1a7eb4aa0bd
-- title:
--   Loc Inh: is Log t Bd R
-- statement:
--   The Loc Inh construction uses the is Log t Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L209-L214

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

theorem PositivityTheory.LocInh.isLog_tBdR : Per6.IsLog l (εO l) (tBdR l) := by sorry
