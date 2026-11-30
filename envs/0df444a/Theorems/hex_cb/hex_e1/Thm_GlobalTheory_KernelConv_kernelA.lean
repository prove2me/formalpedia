-- Prove2me | Theorems.hex_cb.hex_e1.Thm_GlobalTheory_KernelConv_kernelA
-- name    : GlobalTheory.KernelConv.kernelA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:20.284703+00:00
-- url     : https://prove2.me/theorems/cbe15cc0-2ff2-5001-bc94-2add567dcc97
-- title:
--   Kernel Conv: kernel A
-- statement:
--   The Kernel Conv construction uses the kernel A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergenceProperties.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergenceProperties.lean#L79-L86

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_ee.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesKernelSummableWithBoundStatement
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAutomorphicKernelDiscreteSeriesTestStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergenceProperties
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
open GlobalTheory GlobalTheory.KernelConv

theorem GlobalTheory.KernelConv.kernelA : KernelA := by sorry
