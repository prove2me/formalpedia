-- Prove2me | Theorems.hex_c8.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_IntW_mono_b574a23eecc2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_IntW_mono_b574a23eecc2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:26:00.31952+00:00
-- url     : https://prove2.me/theorems/c8b62b9c-2fcf-57bf-8d15-18d72d996fe4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral Int W mono b574a23eecc2: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral Int W mono b574a23eecc2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral Int W mono b574a23eecc2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral Int W mono b574a23eecc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedSumDecompositionDenominators.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedSumDecompositionDenominators.lean#L29-L33

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_5e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBounded
import Definitions.hex_2b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceSummable
import Definitions.hex_22.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDifferentiableLeftStrip
import Definitions.hex_c6.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedSumDecompositionDenominators
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.Integral

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_IntW_mono_b574a23eecc2 {l K K' r : ℕ} {v : (Fin r → ℕ) → ℚ} (h : IntW l K v) (hK : K ≤ K') :
    IntW l K' v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«Integral».«IntW».«mono» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_IntW_mono_b574a23eecc2
