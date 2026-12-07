-- Prove2me | Theorems.hex_a3.hex_af.Thm_GlobalTheory_CompanionTheory_TailLocPow_hint_smul
-- name    : GlobalTheory.CompanionTheory.TailLocPow.hint_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:18.284161+00:00
-- url     : https://prove2.me/theorems/a3afe3f0-b754-5297-bef5-e0114d9907a0
-- title:
--   Tail Loc Pow: hint smul
-- statement:
--   The Tail Loc Pow construction uses the hint smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocMIterateDiag.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocMIterateDiag.lean#L23-L36

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F (LF)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TailLocPow

theorem GlobalTheory.CompanionTheory.TailLocPow.hint_smul {H : Type} [Group H] (K : Subgroup H) (c : ℂ) (u : H → ℂ) :
    hint K (fun x => c * u x) = c * hint K u := by sorry
