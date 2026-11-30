-- Prove2me | Theorems.hex_a6.hex_2a.Thm_GlobalTheory_GoodCharsCompare_label_inv
-- name    : GlobalTheory.GoodCharsCompare.label_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:22.23558+00:00
-- url     : https://prove2.me/theorems/a62a12f8-2b86-54c0-8f4a-5e64478c6194
-- title:
--   Good Chars Compare: label inv
-- statement:
--   The Good Chars Compare construction uses the label inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L372-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L372-L378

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

theorem GlobalTheory.GoodCharsCompare.label_inv {ω : Fbar g →*₀ ℂ} {θ : (ZMod g)ˣ → ℂ} {a : (ZMod g)ˣ}
    (h : IsTameLabel ω θ a) : IsTameLabel ω (fun z => (θ z)⁻¹) a⁻¹ := by sorry
