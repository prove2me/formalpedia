-- Prove2me | Theorems.hex_b7.hex_f3.Thm_Cmp6_zero_ext
-- name    : Cmp6.zero_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:17.682486+00:00
-- url     : https://prove2.me/theorems/b7f3d9e2-6742-547f-a1b7-38a61f91ec8e
-- title:
--   Cmp6: zero ext
-- statement:
--   The Cmp6 construction uses the zero ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L45-L61

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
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
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.zero_ext {F G : Reformulated.AutPerF.AcrisZero l (OC l) →+* ACris.ACris ℂ_[l] l}
    (h : ∀ w : Reformulated.AutPerF.Ainf l (OC l), F (algebraMap _ _ w) = G (algebraMap _ _ w))
    (a : Reformulated.AutPerF.AcrisZero l (OC l)) : F a = G a := by sorry
