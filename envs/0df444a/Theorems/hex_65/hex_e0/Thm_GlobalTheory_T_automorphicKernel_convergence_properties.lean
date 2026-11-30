-- Prove2me | Theorems.hex_65.hex_e0.Thm_GlobalTheory_T_automorphicKernel_convergence_properties
-- name    : GlobalTheory.T.automorphicKernel_convergence_properties
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:45:01.669887+00:00
-- url     : https://prove2.me/theorems/65e01d4f-4f26-5533-adf2-2b1a0e0a75ee
-- title:
--   T: automorphic Kernel convergence properties
-- statement:
--   The T construction uses the automorphic Kernel convergence properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergencePropertiesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergencePropertiesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergenceProperties
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergencePropertiesStatement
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

theorem GlobalTheory.T.automorphicKernel_convergence_properties : KernelA := by sorry
