-- Prove2me | Theorems.hex_80.hex_25.Thm_GlobalTheory_CompanionTheory_SizeCont_sizeCont
-- name    : GlobalTheory.CompanionTheory.SizeCont.sizeCont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:23:07.709813+00:00
-- url     : https://prove2.me/theorems/8025397c-99c1-5e0d-b37f-dfa8ecb37b80
-- title:
--   Size Cont: size Cont
-- statement:
--   The Size Cont construction uses the size Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLogSizeM.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLogSizeM.lean#L74-L77

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Definitions.hex_f2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLogSizeM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GlobalTheory.CompanionTheory.Size
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SizeCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SizeCont.sizeCont : SzFin → SizeCont := by sorry
