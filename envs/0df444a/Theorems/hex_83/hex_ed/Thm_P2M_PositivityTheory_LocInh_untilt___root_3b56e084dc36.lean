-- Prove2me | Theorems.hex_83.hex_ed.Thm_P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36
-- name    : P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:14.626536+00:00
-- url     : https://prove2.me/theorems/83ed6865-ab0d-580f-bf72-a2fa51246f70
-- title:
--   P2 M Positivity Theory Loc Inh untilt   root 3b56e084dc36: P2 M Positivity Theory Loc Inh untilt   root 3b56e084dc36
-- statement:
--   The P2 M Positivity Theory Loc Inh untilt   root 3b56e084dc36 construction uses the P2 M Positivity Theory Loc Inh untilt   root 3b56e084dc36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L33-L36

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

theorem P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36 (AI : LocAinf l P) :
    PreTilt.untilt ((frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).symm
      (Per6.tiltMap l AI.ε)) = Per6.intEquiv l (AI.ζ 1) := by sorry

alias «PositivityTheory».«LocInh».«untilt_ε_root» := P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36
