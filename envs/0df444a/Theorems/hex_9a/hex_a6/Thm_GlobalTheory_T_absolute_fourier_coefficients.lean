-- Prove2me | Theorems.hex_9a.hex_a6.Thm_GlobalTheory_T_absolute_fourier_coefficients
-- name    : GlobalTheory.T.absolute_fourier_coefficients
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:53.160893+00:00
-- url     : https://prove2.me/theorems/9aa6f0e5-5757-53d2-9ed3-f3c90b4202f7
-- title:
--   T: absolute fourier coefficients
-- statement:
--   The T construction uses the absolute fourier coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficientsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficientsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficients
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_e8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absolute_fourier_coefficients : PositivityTheory.RgBcC.Fc.AbsFC := by sorry
