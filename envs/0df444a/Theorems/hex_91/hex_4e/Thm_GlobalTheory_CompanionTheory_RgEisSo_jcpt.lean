-- Prove2me | Theorems.hex_91.hex_4e.Thm_GlobalTheory_CompanionTheory_RgEisSo_jcpt
-- name    : GlobalTheory.CompanionTheory.RgEisSo.jcpt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:54:22.001565+00:00
-- url     : https://prove2.me/theorems/914efaeb-cbd0-5e61-87a5-aa8e10fd9c8a
-- title:
--   Rg Eis So: jcpt
-- statement:
--   The Rg Eis So construction uses the jcpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Jcpt.lean#L7-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Jcpt.lean#L7-L100

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Jcpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo

theorem GlobalTheory.CompanionTheory.RgEisSo.jcpt : StdGood → GrpTop → JTop → JCpt := by sorry
