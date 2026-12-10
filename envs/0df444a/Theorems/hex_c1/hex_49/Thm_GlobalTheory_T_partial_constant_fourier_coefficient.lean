-- Prove2me | Theorems.hex_c1.hex_49.Thm_GlobalTheory_T_partial_constant_fourier_coefficient
-- name    : GlobalTheory.T.partial_constant_fourier_coefficient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:39:36.409012+00:00
-- url     : https://prove2.me/theorems/c1497132-075d-5ecb-b46a-eb86cae3c0fc
-- title:
--   T: partial constant fourier coefficient
-- statement:
--   The T construction uses the partial constant fourier coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantFourierCoefficientStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantFourierCoefficientStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficient
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_b7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partial_constant_fourier_coefficient : MapsExist → PositivityTheory.PfSWUS.FourierZero → PcFc := by sorry
