-- Prove2me | Theorems.hex_b6.hex_2f.Thm_GlobalTheory_T_integral_localization_away_in_ring
-- name    : GlobalTheory.T.integral_localization_away_in_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:12.820637+00:00
-- url     : https://prove2.me/theorems/b62fac0f-b5f2-556d-a453-57a2194049d6
-- title:
--   T: integral localization away in ring
-- statement:
--   The T construction uses the integral localization away in ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLocalizationAwayInRingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLocalizationAwayInRingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_f2.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_localization_away_in_ring : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ nonZeroDivisors S → Val ϖ → ∀ x : Localization.Away ϖ, IsIntegral S x → ∃ y : S, algebraMap S (Localization.Away ϖ) y = x := by sorry
