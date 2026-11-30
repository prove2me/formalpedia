-- Prove2me | Theorems.hex_73.hex_50.Thm_GlobalTheory_T_gelfand_series_shift_identity
-- name    : GlobalTheory.T.gelfand_series_shift_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:34:13.7388+00:00
-- url     : https://prove2.me/theorems/73502f92-7077-5a11-8342-fe4461bd0eaf
-- title:
--   T: gelfand series shift identity
-- statement:
--   The T construction uses the gelfand series shift identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandSeriesShiftIdentityStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandSeriesShiftIdentityStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ae.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentity
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gelfand_series_shift_identity : ∀ (n : ℕ) (c : Fin n → ℂ), (1 - PowerSeries.X * gser c) * ∏ a, (1 - PowerSeries.C (c a + ((n : ℂ) - 1) / 2) * PowerSeries.X) = ∏ a, (1 - PowerSeries.C (c a + ((n : ℂ) - 1) / 2 + 1) * PowerSeries.X) := by sorry
