-- Prove2me | Theorems.hex_c7.hex_b5.Thm_GlobalTheory_T_whittakerDimension_pos_of_cuspidal_character
-- name    : GlobalTheory.T.whittakerDimension_pos_of_cuspidal_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:42:13.625118+00:00
-- url     : https://prove2.me/theorems/c7b52667-e52a-5daa-8d75-f93925886239
-- title:
--   T: whittaker Dimension pos of cuspidal character
-- statement:
--   The T construction uses the whittaker Dimension pos of cuspidal character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionPosOfCuspidalCharacterStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionPosOfCuspidalCharacterStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacter
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_d6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittakerDimension_pos_of_cuspidal_character : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (d : ℕ) (χ : Gn g d → ℂ), IsCusp χ → ∃ m : ℕ, 0 < m ∧ wh ψ χ = m := by sorry
