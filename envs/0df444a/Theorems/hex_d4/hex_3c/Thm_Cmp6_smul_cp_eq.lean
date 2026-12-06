-- Prove2me | Theorems.hex_d4.hex_3c.Thm_Cmp6_smul_cp_eq
-- name    : Cmp6.smul_cp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:14.964254+00:00
-- url     : https://prove2.me/theorems/d43cd69b-782c-5e7c-b540-5bd456b74cba
-- title:
--   Cmp6: smul cp eq
-- statement:
--   The Cmp6 construction uses the smul cp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/AinfAlgebraMaps/CAAlgebraMapGOC.lean#L17-L21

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

theorem Cmp6.smul_cp_eq (g : GQ l) (y : ℂ_[l]) : g • y = galCp (Formalism.Per6.toBot g) y := by sorry
