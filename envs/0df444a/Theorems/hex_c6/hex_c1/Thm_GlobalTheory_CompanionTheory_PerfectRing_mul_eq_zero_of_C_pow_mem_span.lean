-- Prove2me | Theorems.hex_c6.hex_c1.Thm_GlobalTheory_CompanionTheory_PerfectRing_mul_eq_zero_of_C_pow_mem_span
-- name    : GlobalTheory.CompanionTheory.PerfectRing.mul_eq_zero_of_C_pow_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:23.21579+00:00
-- url     : https://prove2.me/theorems/c6c1f853-0b7d-5968-8b8b-dc08857d3787
-- title:
--   Perfect Ring: mul eq zero of C pow mem span
-- statement:
--   The Perfect Ring construction uses the mul eq zero of C pow mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulEqZeroOfCPowMemSpan.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulEqZeroOfCPowMemSpan.lean#L10-L35

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_97.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqZeroOfCPowMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectRing

theorem GlobalTheory.CompanionTheory.PerfectRing.mul_eq_zero_of_C_pow_mem_span (K : Type) [CommRing K]
    (hred : ∀ (x : K) (n : ℕ), x ^ n = 0 → x = 0) (f g a : K) (n : ℕ)
    (h : (Polynomial.C a) ^ n ∈
      Ideal.span {Polynomial.C f - Polynomial.X * Polynomial.C g}) : g * a = 0 := by sorry
