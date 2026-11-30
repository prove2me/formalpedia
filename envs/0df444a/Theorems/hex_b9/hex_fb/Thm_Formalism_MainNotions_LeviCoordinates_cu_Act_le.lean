-- Prove2me | Theorems.hex_b9.hex_fb.Thm_Formalism_MainNotions_LeviCoordinates_cu_Act_le
-- name    : Formalism.MainNotions.LeviCoordinates.cu_Act_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:26.627177+00:00
-- url     : https://prove2.me/theorems/b9fb5b29-f7d9-55fe-a6d5-6800ceb82e84
-- title:
--   Levi Coordinates: cu Act le
-- statement:
--   The Levi Coordinates construction uses the cu Act le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L357-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L357-L377

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem Formalism.MainNotions.LeviCoordinates.cu_Act_le (X : CData) {t c S : ℝ} (hc : 0 < c) (ht : c * Real.exp (-(1 / (X.I.f : ℝ)) * S) ≤ t) :
    cu.Act X t ≤ cu.Act X c * Real.exp (2 * (X.I.n : ℝ) ^ 2 * S) ^ 2 := by sorry
