-- Prove2me | Theorems.hex_b7.hex_2d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_Fr_f2389a9a71a4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_Fr_f2389a9a71a4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:27.753872+00:00
-- url     : https://prove2.me/theorems/b72db6f0-2eee-5594-bcc5-ea22cd3ea34e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At Fr f2389a9a71a4: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At Fr f2389a9a71
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At Fr f2389a9a71a4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At Fr f2389a9a71a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L54-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L54-L81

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_Fr_f2389a9a71a4 (a : ι → Fin r → ℝ) (b : ι → ℝ) (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j)
    (s : ℂ) (β : ι → ℕ) (i : Fin r) (x : Fin r → ℝ) (τ : ℝ)
    (hy : ∀ k, 0 ≤ (x + τ • (Pi.single i 1 : Fin r → ℝ)) k) :
    HasDerivAt (fun t : ℝ => Fr a b s β (x + t • (Pi.single i 1 : Fin r → ℝ)))
      (∑ j, (-s - (β j : ℂ)) * (a j i : ℂ) *
        Fr a b s (β + Pi.single j 1) (x + τ • (Pi.single i 1 : Fin r → ℝ))) τ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DerivDLR».«hasDerivAt_Fr» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_Fr_f2389a9a71a4
