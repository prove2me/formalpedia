-- Prove2me | Theorems.hex_61.hex_cd.Thm_GlobalTheory_T_existence_test_functions
-- name    : GlobalTheory.T.existence_test_functions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:08.685125+00:00
-- url     : https://prove2.me/theorems/61cd3fc3-3b98-594b-a271-15ceab9891bb
-- title:
--   T: existence test functions
-- statement:
--   The T construction uses the existence test functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctionsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctionsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ee.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existence_test_functions : TestEx := by sorry
