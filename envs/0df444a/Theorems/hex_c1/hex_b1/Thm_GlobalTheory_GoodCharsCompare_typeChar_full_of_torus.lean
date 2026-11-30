-- Prove2me | Theorems.hex_c1.hex_b1.Thm_GlobalTheory_GoodCharsCompare_typeChar_full_of_torus
-- name    : GlobalTheory.GoodCharsCompare.typeChar_full_of_torus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:21.642123+00:00
-- url     : https://prove2.me/theorems/c1b12fee-1203-5ac2-b4a8-76ff6eee77e9
-- title:
--   Good Chars Compare: type Char full of torus
-- statement:
--   The Good Chars Compare construction uses the type Char full of torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L427-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L427-L502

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

theorem GlobalTheory.GoodCharsCompare.typeChar_full_of_torus (H : CuspidalCharacterFormula) {ι : (Fbar g)ˣ →* ℂˣ} {ω : Fbar g →*₀ ℂ}
    (hω : Function.Injective ω) (he : Ext ι ω) {r : ℕ} {f : (ZMod g)[X]} {ch : GL (Fin r) (ZMod g) → ℂ}
    (h : IndefiniteRowSideFullHecke.TameCharacterTorusValues.IsTypeChar ι f ch) : IndefiniteRowSideFullHecke.CuspValueComparison.IsTypeChar ω f ch := by sorry
