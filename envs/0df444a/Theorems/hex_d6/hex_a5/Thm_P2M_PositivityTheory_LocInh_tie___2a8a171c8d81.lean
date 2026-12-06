-- Prove2me | Theorems.hex_d6.hex_a5.Thm_P2M_PositivityTheory_LocInh_tie___2a8a171c8d81
-- name    : P2M_PositivityTheory_LocInh_tie___2a8a171c8d81
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:16.348846+00:00
-- url     : https://prove2.me/theorems/d6a5708e-25cc-57f0-89af-09f0d3a44f9e
-- title:
--   P2 M Positivity Theory Loc Inh tie   2a8a171c8d81: P2 M Positivity Theory Loc Inh tie   2a8a171c8d81
-- statement:
--   The P2 M Positivity Theory Loc Inh tie   2a8a171c8d81 construction uses the P2 M Positivity Theory Loc Inh tie   2a8a171c8d81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L56-L59

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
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
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied6 l P AI)

theorem P2M_PositivityTheory_LocInh_tie___2a8a171c8d81 (b : P.R.B) : T.eD (P.ιB b) = ιCD l (T.eB b) := by sorry

alias «PositivityTheory».«LocInh».«tie_ι» := P2M_PositivityTheory_LocInh_tie___2a8a171c8d81
