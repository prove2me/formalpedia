-- Prove2me | Theorems.hex_63.hex_25.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_eq_at_neg_of_eq_right_db96b37ec025
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_eq_at_neg_of_eq_right_db96b37ec025
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:17.309478+00:00
-- url     : https://prove2.me/theorems/6325cee8-e04d-554e-bba8-edcbd2bdfb3f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel eq at neg of eq right db96b37ec025: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel eq at neg of eq right db96b37ec025
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel eq at neg of eq right db96b37ec025 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel eq at neg of eq right db96b37ec025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZetaSpecialValueDenominatorBound.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZetaSpecialValueDenominatorBound.lean#L15-L67

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_11.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedSumDecompositionDenominatorsStatement
import Definitions.hex_fa.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRationalStatement
import Definitions.hex_67.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeightSumAsFiniteDifferencesStatement
import Definitions.hex_cf.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesSummableRightHalfPlaneStatement
import Definitions.hex_6a.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_eq_at_neg_of_eq_right_db96b37ec025 (k p : ℕ) (hp : p < k) (T G : ℂ → ℂ)
    (hT : DifferentiableOn ℂ T {1}ᶜ) (hG : DifferentiableOn ℂ G {s | -(k : ℝ) < s.re})
    (h : ∀ s : ℂ, 1 < s.re → T s = G s) : T (-(p : ℂ)) = G (-(p : ℂ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«eq_at_neg_of_eq_right» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_eq_at_neg_of_eq_right_db96b37ec025
