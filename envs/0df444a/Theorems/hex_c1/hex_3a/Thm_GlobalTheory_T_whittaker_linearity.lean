-- Prove2me | Theorems.hex_c1.hex_3a.Thm_GlobalTheory_T_whittaker_linearity
-- name    : GlobalTheory.T.whittaker_linearity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:31.693861+00:00
-- url     : https://prove2.me/theorems/c13a8b01-55fa-5b13-8386-8596cab9d952
-- title:
--   T: whittaker linearity
-- statement:
--   The T construction uses the whittaker linearity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_a9.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearityStatement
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

theorem GlobalTheory.T.whittaker_linearity : Ad3.SchwartzSpaceL2.SLin := by sorry
