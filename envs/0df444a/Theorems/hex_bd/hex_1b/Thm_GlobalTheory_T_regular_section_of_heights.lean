-- Prove2me | Theorems.hex_bd.hex_1b.Thm_GlobalTheory_T_regular_section_of_heights
-- name    : GlobalTheory.T.regular_section_of_heights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:25:44.517307+00:00
-- url     : https://prove2.me/theorems/bd1b5bfc-cd47-5d17-8300-adfa1ef8b301
-- title:
--   T: regular section of heights
-- statement:
--   The T construction uses the regular section of heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSectionOfHeightsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSectionOfHeightsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeightsStatement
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

theorem GlobalTheory.T.regular_section_of_heights : HtExist → RSec := by sorry
