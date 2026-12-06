-- Prove2me | Theorems.hex_57.hex_6b.Thm_PositivityTheory_LocInh_maximalIdeal_eq_span_t
-- name    : PositivityTheory.LocInh.maximalIdeal_eq_span_t
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:15.73878+00:00
-- url     : https://prove2.me/theorems/576b980a-42b6-5b53-8906-9ce23b61b422
-- title:
--   Loc Inh: maximal Ideal eq span t
-- statement:
--   The Loc Inh construction uses the maximal Ideal eq span t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L99-L101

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

theorem PositivityTheory.LocInh.maximalIdeal_eq_span_t (AI : LocAinf l P) : IsLocalRing.maximalIdeal (Per6.BdRp l) =
    Ideal.span {fontaineT (Per6.tiltMap l AI.ε) (untilt_ε AI)} := by sorry
