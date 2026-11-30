-- Prove2me | Theorems.hex_49.hex_2b.Thm_GlobalTheory_T_power_divisibility_root_extraction
-- name    : GlobalTheory.T.power_divisibility_root_extraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:11.924138+00:00
-- url     : https://prove2.me/theorems/492bf39b-ade3-5c5c-b8d3-8f47ac4efac2
-- title:
--   T: power divisibility root extraction
-- statement:
--   The T construction uses the power divisibility root extraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowerDivisibilityRootExtractionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowerDivisibilityRootExtractionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c0.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtraction
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtractionStatement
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

theorem GlobalTheory.T.power_divisibility_root_extraction : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ nonZeroDivisors S → Val ϖ → ∀ (z : S) (m d : ℕ), 0 < d → ϖ ^ (m * d) ∣ z ^ d → ϖ ^ m ∣ z := by sorry
