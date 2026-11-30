-- Prove2me | Theorems.hex_cf.hex_20.Thm_Formalism_MainNotions_BridgeCSB_continuous_expLie
-- name    : Formalism.MainNotions.BridgeCSB.continuous_expLie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:57:27.58337+00:00
-- url     : https://prove2.me/theorems/cf206bea-f403-5892-9a3e-000e92beb919
-- title:
--   Bridge CSB: continuous exp Lie
-- statement:
--   The Bridge CSB construction uses the continuous exp Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1126-L1129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1126-L1129

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem Formalism.MainNotions.BridgeCSB.continuous_expLie (S : Set (Mat k r)) :
    Continuous fun x : lieE S => (fun i j => NormedSpace.exp (unrealify (x : EuclideanSpace ℝ _)) i j : Mt k r) := by sorry
