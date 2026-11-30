-- Prove2me | Theorems.hex_a6.hex_33.Thm_GlobalTheory_T_exists_integral_polynomial_torsion_character_level
-- name    : GlobalTheory.T.exists_integral_polynomial_torsion_character_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:42:06.853192+00:00
-- url     : https://prove2.me/theorems/a633c8b5-a2b3-5500-af17-03dced19a266
-- title:
--   T: exists integral polynomial torsion character level
-- statement:
--   The T construction uses the exists integral polynomial torsion character level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralPolynomialTorsionCharacterLevelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralPolynomialTorsionCharacterLevelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevel
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralPolynomialTorsionCharacterLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_polynomial_torsion_character_level : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] (F : FormalGroup K), Intg F.toPowerSeries → ∀ t : ℕ → K, (∀ n, ‖t n‖ < 1) → t 0 = 0 → t 1 ≠ 0 → (∀ n, ev1 (nMul F p) (t (n + 1)) = t n) → ∀ (n : ℕ) (ζ : K), ζ ^ (p ^ n) = 1 → ∃ g : Polynomial K, (∀ k, ‖g.coeff k‖ ≤ 1) ∧ ∀ j : ℕ, g.eval (ev1 (nMul F j) (t n)) = ζ ^ j := by sorry
