-- Prove2me | Theorems.hex_af.hex_6c.Thm_GlobalTheory_GoodCharsCompare_cuspVal_congr
-- name    : GlobalTheory.GoodCharsCompare.cuspVal_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:58.423733+00:00
-- url     : https://prove2.me/theorems/af6cc88c-458c-50c5-ac0b-e050b4059c2b
-- title:
--   Good Chars Compare: cusp Val congr
-- statement:
--   The Good Chars Compare construction uses the cusp Val congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L126-L135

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

theorem GlobalTheory.GoodCharsCompare.cuspVal_congr {ω ω' : Fbar g →*₀ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (ZMod g)}
    (hM : M.det ≠ 0) {x x' : Fbar g} (h : ∀ y : Fbar g, y ^ (g ^ Fintype.card ι - 1) = 1 →
      labelChar ω' (Fintype.card ι) x y = labelChar ω (Fintype.card ι) x' y) : cuspVal ω' x M = cuspVal ω x' M := by sorry
