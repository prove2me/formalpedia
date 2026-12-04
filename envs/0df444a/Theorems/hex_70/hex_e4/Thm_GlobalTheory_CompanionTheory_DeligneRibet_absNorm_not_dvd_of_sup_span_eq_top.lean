-- Prove2me | Theorems.hex_70.hex_e4.Thm_GlobalTheory_CompanionTheory_DeligneRibet_absNorm_not_dvd_of_sup_span_eq_top
-- name    : GlobalTheory.CompanionTheory.DeligneRibet.absNorm_not_dvd_of_sup_span_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:43.897204+00:00
-- url     : https://prove2.me/theorems/70e460da-aad3-5ac7-a902-cbc3843578c2
-- title:
--   Deligne Ribet: abs Norm not dvd of sup span eq top
-- statement:
--   The Deligne Ribet construction uses the abs Norm not dvd of sup span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimeNotDividingCoprimeIdealNorm.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimeNotDividingCoprimeIdealNorm.lean#L8-L42

import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_22.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimeNotDividingCoprimeIdealNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeligneRibet

theorem GlobalTheory.CompanionTheory.DeligneRibet.absNorm_not_dvd_of_sup_span_eq_top :
    ∀ (F : Type) [Field F] [NumberField F] (l : ℕ), l.Prime → ∀ 𝔟 : Ideal (𝓞 F),
      𝔟 ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ → ¬ l ∣ Ideal.absNorm 𝔟 := by sorry
