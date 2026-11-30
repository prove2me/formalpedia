-- Prove2me | Theorems.hex_ac.hex_e4.Thm_PI_WUN_exp_entry_of_InA
-- name    : PI.WUN.exp_entry_of_InA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:55.875885+00:00
-- url     : https://prove2.me/theorems/ace4209f-008d-48ab-b6b0-7989dd85c465
-- title:
--   WUN: exp entry of In A
-- statement:
--   The WUN construction uses the exp entry of In A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/UnitNorm/UnrealifyRealify.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/UnitNorm/UnrealifyRealify.lean#L143-L152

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem PI.WUN.exp_entry_of_InA {X : Mx k r} (i j : Fin (2 * r + k + 1)) (h : ∀ n : ℕ, (X ^ (n + 1)) i j = 0) :
    (NormedSpace.exp X) i j = if i = j then 1 else 0 := by sorry
