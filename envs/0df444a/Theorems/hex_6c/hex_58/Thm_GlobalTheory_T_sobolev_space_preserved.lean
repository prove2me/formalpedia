-- Prove2me | Theorems.hex_6c.hex_58.Thm_GlobalTheory_T_sobolev_space_preserved
-- name    : GlobalTheory.T.sobolev_space_preserved
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:18:40.037801+00:00
-- url     : https://prove2.me/theorems/6c581270-1c75-5b7a-b8e2-5ea6cf142f6a
-- title:
--   T: sobolev space preserved
-- statement:
--   The T construction uses the sobolev space preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpacePreservedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpacePreservedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreserved
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreservedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sobolev_space_preserved : PositivityTheory.RgBcC.Fc.PresSob := by sorry
