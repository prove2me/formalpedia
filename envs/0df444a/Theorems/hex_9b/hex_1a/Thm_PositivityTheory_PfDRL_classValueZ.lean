-- Prove2me | Theorems.hex_9b.hex_1a.Thm_PositivityTheory_PfDRL_classValueZ
-- name    : PositivityTheory.PfDRL.classValueZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:17.781346+00:00
-- url     : https://prove2.me/theorems/9b1a4a50-d718-5227-9a4d-e66cd1c85cd2
-- title:
--   Pf DRL: class Value Z
-- statement:
--   The Pf DRL construction uses the class Value Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeligneRibet/NotDvdAbsNorm.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeligneRibet/NotDvdAbsNorm.lean#L24-L30

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_11.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedSumDecompositionDenominatorsStatement
import Definitions.hex_1f.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassParametrizationExistsStatement
import Definitions.hex_c2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimeNotDividingCoprimeIdealNormStatement
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLargePrimeInRayClassStatement
import Definitions.hex_c4.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormModEqOfRayRelPowModStatement
import Definitions.hex_2e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowModStatement
import Definitions.hex_fa.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRationalStatement
import Definitions.hex_40.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBoundStatement
import Definitions.hex_f1.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassPartialZetaIntegralityStatement
import Definitions.hex_48.hex_96.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_WeightedSummability_WeightedSummable
import Definitions.hex_e2.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_NotDvdAbsNorm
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
open PositivityTheory PositivityTheory.PfDRL

theorem PositivityTheory.PfDRL.classValueZ : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 𝔞 𝔟 𝔠 : Ideal (𝓞 F)) (J : Type) [Fintype J]
    (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r y v → 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime →
    (∀ j i, v j i ∉ 𝔠 * 𝔟) → ∀ T : ℂ → ℂ, DifferentiableOn ℂ T {1}ᶜ →
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
        (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s)) →
      ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, T (1 - (k : ℂ)) = (q : ℂ) ∧
        ∀ l : ℕ, l.Prime → l ≠ Ideal.absNorm 𝔠 → ¬ l ∣ Ideal.absNorm 𝔟 → 0 ≤ padicValRat l q := by sorry
