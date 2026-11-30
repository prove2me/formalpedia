-- Prove2me | Theorems.hex_c7.hex_a8.Thm_GlobalTheory_T_unitary_jacquet_nonzero
-- name    : GlobalTheory.T.unitary_jacquet_nonzero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:08:29.444202+00:00
-- url     : https://prove2.me/theorems/c7a85ffc-b4f2-582d-9348-d12adc0f6a80
-- title:
--   T: unitary jacquet nonzero
-- statement:
--   The T construction uses the unitary jacquet nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetNonzeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetNonzeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_44.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzero
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_70.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_jacquet_nonzero : PositivityTheory.SphericalProduct.JacNeU := by sorry
