-- Prove2me | Theorems.hex_8e.hex_70.Thm_GlobalTheory_CompanionTheory_SatakeBound_twisted_column_average_exists
-- name    : GlobalTheory.CompanionTheory.SatakeBound.twisted_column_average_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:01.426268+00:00
-- url     : https://prove2.me/theorems/8e70129d-41ec-5464-bdf8-853a2299b497
-- title:
--   Satake Bound: twisted column average exists
-- statement:
--   The Satake Bound construction uses the twisted column average exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedColumnAverageExists.lean#L58-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedColumnAverageExists.lean#L58-L135

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_ff.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedColumnAverageExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology PositivityTheory.JacquetShalikaLocal GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal
  GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound

theorem GlobalTheory.CompanionTheory.SatakeBound.twisted_column_average_exists : L0 → L3 := by sorry
