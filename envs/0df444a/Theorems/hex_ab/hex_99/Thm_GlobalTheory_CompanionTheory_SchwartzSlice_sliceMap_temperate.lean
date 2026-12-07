-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_SchwartzSlice_sliceMap_temperate
-- name    : GlobalTheory.CompanionTheory.SchwartzSlice.sliceMap_temperate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:54.77272+00:00
-- url     : https://prove2.me/theorems/ab991ea8-3396-5f37-9e2a-29e720e30080
-- title:
--   Schwartz Slice: slice Map temperate
-- statement:
--   The Schwartz Slice construction uses the slice Map temperate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SliceMapTemperate.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SliceMapTemperate.lean#L10-L15

import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchwartzSlice
open Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SchwartzSlice.sliceMap_temperate (X : M23) : (sliceMap X).HasTemperateGrowth := by sorry
