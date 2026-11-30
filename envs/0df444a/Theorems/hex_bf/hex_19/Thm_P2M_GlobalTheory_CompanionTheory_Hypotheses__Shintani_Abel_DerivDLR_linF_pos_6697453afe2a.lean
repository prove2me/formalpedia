-- Prove2me | Theorems.hex_bf.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_pos_6697453afe2a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_pos_6697453afe2a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:27.746689+00:00
-- url     : https://prove2.me/theorems/bf1940d0-3641-5211-a320-ebeebb656b84
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F pos 6697453afe2a: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F pos 6697453afe2a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F pos 6697453afe2a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR lin F pos 6697453afe2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L27-L33

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_b4.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DerivDLR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_pos_6697453afe2a (a : ι → Fin r → ℝ) (b : ι → ℝ) (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j)
    (j : ι) (y : Fin r → ℝ) (hy : ∀ k, 0 ≤ y k) : 0 < linF a b j y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DerivDLR».«linF_pos» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_linF_pos_6697453afe2a
