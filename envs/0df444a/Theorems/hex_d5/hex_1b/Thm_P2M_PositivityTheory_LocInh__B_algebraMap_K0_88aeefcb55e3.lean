-- Prove2me | Theorems.hex_d5.hex_1b.Thm_P2M_PositivityTheory_LocInh__B_algebraMap_K0_88aeefcb55e3
-- name    : P2M_PositivityTheory_LocInh__B_algebraMap_K0_88aeefcb55e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:10.787887+00:00
-- url     : https://prove2.me/theorems/d51b6c9e-cd0d-599a-a93d-7c6706ce36af
-- title:
--   P2 M Positivity Theory Loc Inh  B algebra Map K0 88aeefcb55e3: P2 M Positivity Theory Loc Inh  B algebra Map K0 88aeefcb55e3
-- statement:
--   The P2 M Positivity Theory Loc Inh  B algebra Map K0 88aeefcb55e3 construction uses the P2 M Positivity Theory Loc Inh  B algebra Map K0 88aeefcb55e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L44-L46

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

theorem P2M_PositivityTheory_LocInh__B_algebraMap_K0_88aeefcb55e3 (P : LocPrime l) (K : FinExt l) (c : ↥(K0 K)) :
    P.ιB (algebraMap ↥(K0 K) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := by sorry

alias «PositivityTheory».«LocInh».«ιB_algebraMap_K0» := P2M_PositivityTheory_LocInh__B_algebraMap_K0_88aeefcb55e3
