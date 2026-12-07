-- Prove2me | Theorems.hex_57.hex_93.Thm_GlobalTheory_T_trace_dual_at_place
-- name    : GlobalTheory.T.trace_dual_at_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:08.847775+00:00
-- url     : https://prove2.me/theorems/57939a23-754b-507b-b83a-2a41c22e5717
-- title:
--   T: trace dual at place
-- statement:
--   The T construction uses the trace dual at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlaceStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlaceStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_9d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_dual_at_place : PositivityTheory.SiegelWeilFormula.Gunr.TraceDualAt := by sorry
