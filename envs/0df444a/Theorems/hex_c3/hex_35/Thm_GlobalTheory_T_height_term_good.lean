-- Prove2me | Theorems.hex_c3.hex_35.Thm_GlobalTheory_T_height_term_good
-- name    : GlobalTheory.T.height_term_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:20:47.044836+00:00
-- url     : https://prove2.me/theorems/c335eaa8-7457-530d-9476-57fc06753049
-- title:
--   T: height term good
-- statement:
--   The T construction uses the height term good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGoodStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGoodStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightTermGood
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c8.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightTermGoodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_term_good : HGood := by sorry
