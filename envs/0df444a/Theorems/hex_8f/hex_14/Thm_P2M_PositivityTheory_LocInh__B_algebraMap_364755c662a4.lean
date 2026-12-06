-- Prove2me | Theorems.hex_8f.hex_14.Thm_P2M_PositivityTheory_LocInh__B_algebraMap_364755c662a4
-- name    : P2M_PositivityTheory_LocInh__B_algebraMap_364755c662a4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:35.033321+00:00
-- url     : https://prove2.me/theorems/8f14d0ba-02a2-5ef6-ba59-26b64a05c3a2
-- title:
--   P2 M Positivity Theory Loc Inh  B algebra Map 364755c662a4: P2 M Positivity Theory Loc Inh  B algebra Map 364755c662a4
-- statement:
--   The P2 M Positivity Theory Loc Inh  B algebra Map 364755c662a4 construction uses the P2 M Positivity Theory Loc Inh  B algebra Map 364755c662a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L48-L52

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

theorem P2M_PositivityTheory_LocInh__B_algebraMap_364755c662a4 (P : LocPrime l) (c : ↥(MaximalUnramifiedExtension l)) :
    P.ιB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := by sorry

alias «PositivityTheory».«LocInh».«ιB_algebraMap» := P2M_PositivityTheory_LocInh__B_algebraMap_364755c662a4
