-- Prove2me | Theorems.hex_86.hex_58.Thm_GlobalTheory_T_infinite_vector_measure_isAddHaar
-- name    : GlobalTheory.T.infinite_vector_measure_isAddHaar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:47:04.349632+00:00
-- url     : https://prove2.me/theorems/8658125c-5101-5b35-9a8a-02ac5705bd1e
-- title:
--   T: infinite vector measure is Add Haar
-- statement:
--   The T construction uses the infinite vector measure is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteVectorMeasureIsAddHaarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteVectorMeasureIsAddHaarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ca.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaar
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.infinite_vector_measure_isAddHaar : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (k : ℕ), (nuInf E k).IsAddHaarMeasure := by sorry
