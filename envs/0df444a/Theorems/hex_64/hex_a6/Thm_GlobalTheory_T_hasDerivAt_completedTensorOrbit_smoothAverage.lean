-- Prove2me | Theorems.hex_64.hex_a6.Thm_GlobalTheory_T_hasDerivAt_completedTensorOrbit_smoothAverage
-- name    : GlobalTheory.T.hasDerivAt_completedTensorOrbit_smoothAverage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:37:58.656566+00:00
-- url     : https://prove2.me/theorems/64a65dbd-957f-5b3d-ab8d-4313556a2b1d
-- title:
--   T: has Deriv At completed Tensor Orbit smooth Average
-- statement:
--   The T construction uses the has Deriv At completed Tensor Orbit smooth Average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtCompletedTensorOrbitSmoothAverageStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtCompletedTensorOrbitSmoothAverageStatement.lean#L8-L9

import Mathlib
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtCompletedTensorOrbitSmoothAverage
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_fa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtCompletedTensorOrbitSmoothAverageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDerivAt_completedTensorOrbit_smoothAverage : ∀ (B : RowsAut) (F : (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) → ℂ) (E : gInf B) (w : B.Hs), IsURep B.σs → ContDiff ℝ ∞ F → HasCompactSupport F → ∃ F' : (InfinitePlace B.I.F → Fin B.I.n → Fin B.I.n → ℂ) → ℂ, ContDiff ℝ ∞ F' ∧ HasCompactSupport F' ∧ HasDerivAt (orbit B E (∫ g, F (fun v i j => uMat (g v) i j) • B.σs g w ∂(muInf B.I))) (∫ g, F' (fun v i j => uMat (g v) i j) • B.σs g w ∂(muInf B.I)) 0 := by sorry
