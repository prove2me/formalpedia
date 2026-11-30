-- Prove2me | Theorems.hex_9d.hex_15.Thm_GlobalTheory_T_continuous_automorphicKernel_discreteSeriesTest
-- name    : GlobalTheory.T.continuous_automorphicKernel_discreteSeriesTest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:19:58.708886+00:00
-- url     : https://prove2.me/theorems/9d15e1e3-afca-5589-a4ec-9e0e994d52ab
-- title:
--   T: continuous automorphic Kernel discrete Series Test
-- statement:
--   The T construction uses the continuous automorphic Kernel discrete Series Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousAutomorphicKernelDiscreteSeriesTestStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousAutomorphicKernelDiscreteSeriesTestStatement.lean#L9-L10

import Mathlib
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAutomorphicKernelDiscreteSeriesTest
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAutomorphicKernelDiscreteSeriesTestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_automorphicKernel_discreteSeriesTest : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ), IsDSData B d → 1 ≤ B.I.n → LocDec B h → HBig B 32 h → Continuous (fun p : B.I.GA × B.I.GA => kern B.I (phe B d) p.1 p.2) := by sorry
