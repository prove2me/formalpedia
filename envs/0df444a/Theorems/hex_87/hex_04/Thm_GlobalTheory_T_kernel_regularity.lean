-- Prove2me | Theorems.hex_87.hex_04.Thm_GlobalTheory_T_kernel_regularity
-- name    : GlobalTheory.T.kernel_regularity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:58.697259+00:00
-- url     : https://prove2.me/theorems/8704d4c2-258e-5a00-846a-f0b439714b6b
-- title:
--   T: kernel regularity
-- statement:
--   The T construction uses the kernel regularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRegularityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_33.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRegularity
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_ac.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRegularityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_regularity : PositivityTheory.RgBcC.Fc.KerCore := by sorry
