-- Prove2me | Theorems.hex_8a.hex_d4.Thm_Cmp6_epsilon_isPrimitive
-- name    : Cmp6.epsilon_isPrimitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:00.875907+00:00
-- url     : https://prove2.me/theorems/8ad4d83e-41e2-504d-84dc-d7e6d9b60121
-- title:
--   Cmp6: epsilon is Primitive
-- statement:
--   The Cmp6 construction uses the epsilon is Primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PrimitiveEpsilon/UntiltEpsilonEqOne.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PrimitiveEpsilon/UntiltEpsilonEqOne.lean#L28-L35

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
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

theorem Cmp6.epsilon_isPrimitive : Reformulated.AutPerF.IsPrimitive (eps0 l) := by sorry
