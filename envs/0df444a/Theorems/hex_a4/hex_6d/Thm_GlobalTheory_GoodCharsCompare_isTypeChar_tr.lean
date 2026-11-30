-- Prove2me | Theorems.hex_a4.hex_6d.Thm_GlobalTheory_GoodCharsCompare_isTypeChar_tr
-- name    : GlobalTheory.GoodCharsCompare.isTypeChar_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:12.024429+00:00
-- url     : https://prove2.me/theorems/a46dc44a-7aea-51bf-af5d-dbd5f606388a
-- title:
--   Good Chars Compare: is Type Char tr
-- statement:
--   The Good Chars Compare construction uses the is Type Char tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L291-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L291-L306

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.isTypeChar_tr {ω ω' : Fbar g →*₀ ℂ} {β : Fbar g ≃* Fbar g}
    (hβ : ∀ d, 0 < d → ∀ x y : Fbar g, x ^ (g ^ d - 1) = 1 → y ^ (g ^ d - 1) = 1 →
      labelChar ω' d x y = labelChar ω d (β x) y) {r : ℕ} {f f' : (ZMod g)[X]} (h0 : f.coeff 0 ≠ 0) (hf : Tr β f f')
    {ch : GL (Fin r) (ZMod g) → ℂ} (h : IndefiniteRowSideFullHecke.CuspValueComparison.IsTypeChar ω' f ch) : IndefiniteRowSideFullHecke.CuspValueComparison.IsTypeChar ω f' ch := by sorry
