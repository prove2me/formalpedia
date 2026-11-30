-- Prove2me | Theorems.hex_5f.hex_ed.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_DLR_Fr_68d16ff408ba
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_DLR_Fr_68d16ff408ba
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:27.662616+00:00
-- url     : https://prove2.me/theorems/5fed8825-b694-559d-8cd9-41d69d3e7950
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At DLR Fr 68d16ff408ba: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At DLR Fr 68
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At DLR Fr 68d16ff408ba construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At DLR Fr 68d16ff408ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L83-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L83-L122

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_DLR_Fr_68d16ff408ba (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) (a : ι → Fin r → ℝ)
    (b : ι → ℝ) (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j)
    (s : ℂ) (β : ι → ℕ) (cs : List (Fin r)) (i : Fin r) (x : Fin r → ℝ) (τ : ℝ)
    (hx : ∀ k, 0 ≤ x k) (hτ : 0 ≤ τ) :
    HasDerivAt (fun t : ℝ => DLR cs (Fr a b s β) (x + t • (Pi.single i 1 : Fin r → ℝ)))
      (∑ j, (-s - (β j : ℂ)) * (a j i : ℂ) *
        DLR cs (Fr a b s (β + Pi.single j 1)) (x + τ • (Pi.single i 1 : Fin r → ℝ))) τ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DerivDLR».«hasDerivAt_DLR_Fr» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_DLR_Fr_68d16ff408ba
