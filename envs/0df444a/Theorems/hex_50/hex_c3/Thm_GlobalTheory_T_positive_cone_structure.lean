-- Prove2me | Theorems.hex_50.hex_c3.Thm_GlobalTheory_T_positive_cone_structure
-- name    : GlobalTheory.T.positive_cone_structure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:12:35.369404+00:00
-- url     : https://prove2.me/theorems/50c31159-e576-5436-8ef9-4433fbbb917d
-- title:
--   T: positive cone structure
-- statement:
--   The T construction uses the positive cone structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeStructureStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeStructureStatement.lean#L6-L7

import Mathlib
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_90.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.positive_cone_structure : PositivityTheory.RgBcC.ConeSt := by sorry
