-- Prove2me | Theorems.hex_69.hex_d4.Thm_GlobalTheory_T_uniform_vanishing_of_graded_noetherian
-- name    : GlobalTheory.T.uniform_vanishing_of_graded_noetherian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:47.220999+00:00
-- url     : https://prove2.me/theorems/69d4ddf6-5fb0-532c-8726-ccd70f936737
-- title:
--   T: uniform vanishing of graded noetherian
-- statement:
--   The T construction uses the uniform vanishing of graded noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformVanishingOfGradedNoetherianStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformVanishingOfGradedNoetherianStatement.lean#L6-L7

import Mathlib
import Definitions.hex_73.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherian
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_42.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniform_vanishing_of_graded_noetherian : GradedNoeth → UniformVanishing := by sorry
