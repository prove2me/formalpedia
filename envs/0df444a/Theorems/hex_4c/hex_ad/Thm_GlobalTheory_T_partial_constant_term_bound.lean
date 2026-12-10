-- Prove2me | Theorems.hex_4c.hex_ad.Thm_GlobalTheory_T_partial_constant_term_bound
-- name    : GlobalTheory.T.partial_constant_term_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:11:26.132409+00:00
-- url     : https://prove2.me/theorems/4cad503d-e76c-5850-ba4d-d21ec4667395
-- title:
--   T: partial constant term bound
-- statement:
--   The T construction uses the partial constant term bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_b1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBoundStatement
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

theorem GlobalTheory.T.partial_constant_term_bound : PcBound := by sorry
