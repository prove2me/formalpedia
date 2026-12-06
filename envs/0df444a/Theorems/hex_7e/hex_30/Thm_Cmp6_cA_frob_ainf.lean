-- Prove2me | Theorems.hex_7e.hex_30.Thm_Cmp6_cA_frob_ainf
-- name    : Cmp6.cA_frob_ainf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:12:45.176321+00:00
-- url     : https://prove2.me/theorems/7e301e30-8039-5bbe-9501-65974f26f645
-- title:
--   Cmp6: c A frob ainf
-- statement:
--   The Cmp6 construction uses the c A frob ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/CAFrobAinf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/CAFrobAinf.lean#L11-L15

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_67.hex_c3.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_CAFrobAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.cA_frob_ainf (w : Reformulated.AutPerF.Ainf l (OC l)) :
    cA l (Reformulated.AutPerF.Acris.frob l (OC l) (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) w)) =
      ACris.phi ℂ_[l] l (cA l (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) w)) := by sorry
