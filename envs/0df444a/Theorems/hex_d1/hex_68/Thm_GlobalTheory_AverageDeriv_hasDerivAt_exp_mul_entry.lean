-- Prove2me | Theorems.hex_d1.hex_68.Thm_GlobalTheory_AverageDeriv_hasDerivAt_exp_mul_entry
-- name    : GlobalTheory.AverageDeriv.hasDerivAt_exp_mul_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:26:00.45357+00:00
-- url     : https://prove2.me/theorems/d1685464-68fe-5542-8685-880eef7d3969
-- title:
--   Average Deriv: has Deriv At exp mul entry
-- statement:
--   The Average Deriv construction uses the has Deriv At exp mul entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtCompletedTensorOrbitSmoothAverage.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtCompletedTensorOrbitSmoothAverage.lean#L116-L129

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtCompletedTensorOrbitSmoothAverage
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
open GlobalTheory GlobalTheory.AverageDeriv

theorem GlobalTheory.AverageDeriv.hasDerivAt_exp_mul_entry {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • X) * Y) i j) ((X * (NormedSpace.exp (t • X) * Y)) i j) t := by sorry
