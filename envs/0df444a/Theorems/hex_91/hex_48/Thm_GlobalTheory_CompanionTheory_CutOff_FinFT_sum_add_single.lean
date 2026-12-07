-- Prove2me | Theorems.hex_91.hex_48.Thm_GlobalTheory_CompanionTheory_CutOff_FinFT_sum_add_single
-- name    : GlobalTheory.CompanionTheory.CutOff.FinFT.sum_add_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:15:24.070068+00:00
-- url     : https://prove2.me/theorems/9148248e-b036-54ea-9a0d-456b9888f079
-- title:
--   Fin FT: sum add single
-- statement:
--   The Fin FT construction uses the sum add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxFourierIntegralBound.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxFourierIntegralBound.lean#L40-L47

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

theorem GlobalTheory.CompanionTheory.CutOff.FinFT.sum_add_single (f z : Fin k → Af E) (i : Fin k) (a : Af E) :
    ∑ j, (f + Pi.single i a : Fin k → Af E) j * z j = ∑ j, f j * z j + a * z i := by sorry
