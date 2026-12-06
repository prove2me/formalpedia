-- Prove2me | Theorems.hex_5c.hex_e1.Thm_Cmp6_acrisN_algebraMap_ainf
-- name    : Cmp6.acrisN_algebraMap_ainf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:27.489483+00:00
-- url     : https://prove2.me/theorems/5ce14e49-b500-55c8-9050-fa6f7ae718ab
-- title:
--   Cmp6: acris N algebra Map ainf
-- statement:
--   The Cmp6 construction uses the acris N algebra Map ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/AcrisNAlgebraMapAinf.lean#L30-L37

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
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

theorem Cmp6.acrisN_algebraMap_ainf (a : Reformulated.AutPerF.Ainf l (NC l)) :
    acrisN l (algebraMap (Reformulated.AutPerF.Ainf l (NC l)) (Reformulated.AutPerF.Acris l (NC l)) a) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) a := by sorry
