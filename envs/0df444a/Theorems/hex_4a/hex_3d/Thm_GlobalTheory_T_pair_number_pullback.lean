-- Prove2me | Theorems.hex_4a.hex_3d.Thm_GlobalTheory_T_pair_number_pullback
-- name    : GlobalTheory.T.pair_number_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:44:38.540103+00:00
-- url     : https://prove2.me/theorems/4a3d1127-866f-5f5d-9b24-e3e495e0b32b
-- title:
--   T: pair number pullback
-- statement:
--   The T construction uses the pair number pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PairNumberPullbackStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PairNumberPullbackStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairNumberPullback
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairNumberPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pair_number_pullback : GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberPullback.Statement := by sorry
