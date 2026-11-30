-- Prove2me | Theorems.hex_4b.hex_e7.Thm_GlobalTheory_CompanionTheory_PerfectRing_laurent_eq_toLaurent_sub_invert
-- name    : GlobalTheory.CompanionTheory.PerfectRing.laurent_eq_toLaurent_sub_invert
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:35.744852+00:00
-- url     : https://prove2.me/theorems/4be77d5c-97a3-5523-bbc1-3b87c9b619e2
-- title:
--   Perfect Ring: laurent eq to Laurent sub invert
-- statement:
--   The Perfect Ring construction uses the laurent eq to Laurent sub invert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentEqToLaurentSubInvert.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentEqToLaurentSubInvert.lean#L10-L30

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ec.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRingHomPowPrimePow
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_de.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentEqToLaurentSubInvert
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

theorem GlobalTheory.CompanionTheory.PerfectRing.laurent_eq_toLaurent_sub_invert {K : Type} [CommRing K] (h : K[T;T⁻¹]) :
    ∃ α β : Polynomial K, h = Polynomial.toLaurent α -
      LaurentPolynomial.invert (Polynomial.toLaurent β) := by sorry
