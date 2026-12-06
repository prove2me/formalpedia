-- Prove2me | Theorems.hex_c7.hex_1a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_abelValue_mem_zInv_8ecfb2734559
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_abelValue_mem_zInv_8ecfb2734559
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:08:57.921555+00:00
-- url     : https://prove2.me/theorems/c71a0011-7132-5e95-9e9b-e1ad7d8f2bb0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel abel Value mem z Inv 8ecfb2734559: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel abel Value mem z Inv 8ecfb2734559
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel abel Value mem z Inv 8ecfb2734559 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel abel Value mem z Inv 8ecfb2734559 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZetaSpecialValueDenominatorBound.lean#L69-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZetaSpecialValueDenominatorBound.lean#L69-L94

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_abelValue_mem_zInv_8ecfb2734559 (ι : Type) [Fintype ι] (r l : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ)
    (w : (Fin r → ℕ) → ℚ) (hr : r ≤ Fintype.card ι) (hl : 0 < l) (ha : ∀ j i, 0 < a j i)
    (hb : ∀ j, 0 < b j) (hw : GoodWeight l w) (hz : ∀ m, ∃ z : ℤ, w m = z) (T : ℂ → ℂ)
    (hT : DifferentiableOn ℂ T {1}ᶜ)
    (hS : ∀ s : ℂ, 1 < s.re → HasSum (fun m => (w m : ℂ) * coneTerm a b s m) (T s)) (p : ℕ)
    (hp : ∀ m : Fin r → ℕ, ∃ z : ℤ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (z : ℝ)) :
    ∃ (q : ℚ) (K : ℕ) (z : ℤ), T (-(p : ℂ)) = (q : ℂ) ∧ (l : ℚ) ^ K * q = z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«abelValue_mem_zInv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_abelValue_mem_zInv_8ecfb2734559
