-- Prove2me | Theorems.hex_c7.hex_3f.Thm_GlobalTheory_CompanionTheory_CutOff_nuInf_isAddHaarMeasure
-- name    : GlobalTheory.CompanionTheory.CutOff.nuInf_isAddHaarMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:21:34.798561+00:00
-- url     : https://prove2.me/theorems/c73f59d1-891e-5fde-a81a-ea2445db6278
-- title:
--   Cut Off: nu Inf is Add Haar Measure
-- statement:
--   The Cut Off construction uses the nu Inf is Add Haar Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteVectorMeasureIsAddHaar.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteVectorMeasureIsAddHaar.lean#L13-L20

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_ca.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaar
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (k : ℕ)

theorem GlobalTheory.CompanionTheory.CutOff.nuInf_isAddHaarMeasure : (nuInf E k).IsAddHaarMeasure := by sorry
