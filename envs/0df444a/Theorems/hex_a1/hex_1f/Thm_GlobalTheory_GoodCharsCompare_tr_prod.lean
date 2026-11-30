-- Prove2me | Theorems.hex_a1.hex_1f.Thm_GlobalTheory_GoodCharsCompare_tr_prod
-- name    : GlobalTheory.GoodCharsCompare.tr_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:49.529136+00:00
-- url     : https://prove2.me/theorems/a11f0cbd-55db-555e-8e1b-e0d1a3ae1e63
-- title:
--   Good Chars Compare: tr prod
-- statement:
--   The Good Chars Compare construction uses the tr prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L168-L175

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

theorem GlobalTheory.GoodCharsCompare.tr_prod (β : Fbar g ≃* Fbar g) (s : Finset ℕ) (φ φ' : ℕ → (ZMod g)[X]) (h0 : ∀ c ∈ s, (φ c).Monic)
    (h : ∀ c ∈ s, Tr β (φ c) (φ' c)) : Tr β (∏ c ∈ s, φ c) (∏ c ∈ s, φ' c) := by sorry
