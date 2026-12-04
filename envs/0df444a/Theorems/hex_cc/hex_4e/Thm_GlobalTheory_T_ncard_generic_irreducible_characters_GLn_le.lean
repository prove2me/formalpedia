-- Prove2me | Theorems.hex_cc.hex_4e.Thm_GlobalTheory_T_ncard_generic_irreducible_characters_GLn_le
-- name    : GlobalTheory.T.ncard_generic_irreducible_characters_GLn_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:44:37.229432+00:00
-- url     : https://prove2.me/theorems/cc4e6071-477c-5293-ab69-d37ae168d645
-- title:
--   T: ncard generic irreducible characters GLn le
-- statement:
--   The T construction uses the ncard generic irreducible characters GLn le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardGenericIrreducibleCharactersGLnLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardGenericIrreducibleCharactersGLnLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardGenericIrreducibleCharactersGLnLe
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardGenericIrreducibleCharactersGLnLeStatement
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

theorem GlobalTheory.T.ncard_generic_irreducible_characters_GLn_le : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ n : ℕ, 0 < n → Set.ncard {ρ : Gn g n → ℂ | IsIrr ρ ∧ wh ψ ρ ≠ 0} ≤ g ^ n - g ^ (n - 1) := by sorry
