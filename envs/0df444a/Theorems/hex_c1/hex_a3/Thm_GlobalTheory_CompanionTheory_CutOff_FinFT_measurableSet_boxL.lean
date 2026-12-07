-- Prove2me | Theorems.hex_c1.hex_a3.Thm_GlobalTheory_CompanionTheory_CutOff_FinFT_measurableSet_boxL
-- name    : GlobalTheory.CompanionTheory.CutOff.FinFT.measurableSet_boxL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:16:52.802896+00:00
-- url     : https://prove2.me/theorems/c1a3dd8f-8ae9-5b5e-a6fb-626e2e602e11
-- title:
--   Fin FT: measurable Set box L
-- statement:
--   The Fin FT construction uses the measurable Set box L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxFourierIntegralBound.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxFourierIntegralBound.lean#L13-L20

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_9a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBound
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff GlobalTheory.CompanionTheory.CutOff.FinFT
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.CutOff.FinFT.measurableSet_boxL (L : AddSubgroup (Af E)) (hLo : IsOpen (L : Set (Af E)))
    (c : Fin k → Af E) : MeasurableSet (boxL (L : Set (Af E)) c) := by sorry
