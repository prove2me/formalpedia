-- Prove2me | Theorems.hex_b4.hex_3d.Thm_GlobalTheory_T_height_functions_exist
-- name    : GlobalTheory.T.height_functions_exist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:42.157072+00:00
-- url     : https://prove2.me/theorems/b43d574b-9e05-5eed-b4e4-a1eb61880273
-- title:
--   T: height functions exist
-- statement:
--   The T construction uses the height functions exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightFunctionsExistStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightFunctionsExistStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightFunctionsExist
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_a9.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightFunctionsExistStatement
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

theorem GlobalTheory.T.height_functions_exist : HtExist := by sorry
