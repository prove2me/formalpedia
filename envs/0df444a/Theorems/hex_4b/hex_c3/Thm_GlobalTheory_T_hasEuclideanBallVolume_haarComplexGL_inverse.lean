-- Prove2me | Theorems.hex_4b.hex_c3.Thm_GlobalTheory_T_hasEuclideanBallVolume_haarComplexGL_inverse
-- name    : GlobalTheory.T.hasEuclideanBallVolume_haarComplexGL_inverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:22.220371+00:00
-- url     : https://prove2.me/theorems/4bc36afb-b050-5c65-b47d-e047e77ee911
-- title:
--   T: has Euclidean Ball Volume haar Complex GL inverse
-- statement:
--   The T construction uses the has Euclidean Ball Volume haar Complex GL inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverseStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverseStatement.lean#L6-L7

import Mathlib
import Definitions.hex_92.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverse
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasEuclideanBallVolume_haarComplexGL_inverse : ∀ j : ℕ, IsRadial (ENNReal.ofReal (2 ^ (j ^ 2)) • haarLoc j) (fun x => Formalism.REAL.hs (Matrix.of x - 1) + Formalism.REAL.hs ((Matrix.of x)⁻¹ - 1)) (2 * j ^ 2) := by sorry
