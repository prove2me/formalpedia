-- Prove2me | Theorems.hex_56.hex_0d.Thm_GlobalTheory_CompanionTheory_ValPowDvd_dvd_of_pow_mul_dvd_pow
-- name    : GlobalTheory.CompanionTheory.ValPowDvd.dvd_of_pow_mul_dvd_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:10.92931+00:00
-- url     : https://prove2.me/theorems/560d456e-95d7-4fe6-a828-1e090c030a05
-- title:
--   Val Pow Dvd: dvd of pow mul dvd pow
-- statement:
--   The Val Pow Dvd construction uses the dvd of pow mul dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowerDivisibilityRootExtraction.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowerDivisibilityRootExtraction.lean#L8-L24

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_c0.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ValPowDvd

theorem GlobalTheory.CompanionTheory.ValPowDvd.dvd_of_pow_mul_dvd_pow : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ nonZeroDivisors S → Val ϖ →
    ∀ (z : S) (m d : ℕ), 0 < d → ϖ ^ (m * d) ∣ z ^ d → ϖ ^ m ∣ z := by sorry
