-- Prove2me | Theorems.hex_72.hex_03.Thm_PI_WUN_Hpk_unit
-- name    : PI.WUN.Hpk_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:57:58.896169+00:00
-- url     : https://prove2.me/theorems/72033f59-bfd6-5693-baea-9f8218fb7f35
-- title:
--   WUN: Hpk unit
-- statement:
--   The WUN construction uses the Hpk unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/UnitNorm/UnrealifyRealify.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/UnitNorm/UnrealifyRealify.lean#L57-L60

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open PI PI.WUN
open Formalism.QuantumDeterminants
open Formalism.MainNotions.S (haarLie lieE lieOf unrealify realifyFun)
variable {k r : ℕ}

theorem PI.WUN.Hpk_unit (k r : ℕ) : IsUnit (Hpk k r).det := by sorry
