-- Prove2me | Theorems.hex_b2.hex_06.Thm_GlobalTheory_T_whittaker_smoothness
-- name    : GlobalTheory.T.whittaker_smoothness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:06.973696+00:00
-- url     : https://prove2.me/theorems/b206a685-70ed-51de-bf97-67c9ec0fc638
-- title:
--   T: whittaker smoothness
-- statement:
--   The T construction uses the whittaker smoothness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothnessStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothnessStatement.lean#L7-L8

import Mathlib
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothnessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittaker_smoothness : Ad3.SchwartzSpaceL2.SSmooth := by sorry
