-- Prove2me | Theorems.hex_bc.hex_f5.Thm_P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
-- name    : P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:11.845964+00:00
-- url     : https://prove2.me/theorems/bcf5dcf6-6f9f-5426-a6b8-a6b4f0f76c1a
-- title:
--   P2 M Positivity Theory Loc Inh untilt   root ne one dcff3d2c7a6f: P2 M Positivity Theory Loc Inh untilt   root ne one dcff3d2c7a6f
-- statement:
--   The P2 M Positivity Theory Loc Inh untilt   root ne one dcff3d2c7a6f construction uses the P2 M Positivity Theory Loc Inh untilt   root ne one dcff3d2c7a6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L38-L42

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

theorem P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f (AI : LocAinf l P) :
    PreTilt.untilt ((frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).symm
      (Per6.tiltMap l AI.ε)) ≠ 1 := by sorry

alias «PositivityTheory».«LocInh».«untilt_ε_root_ne_one» := P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
