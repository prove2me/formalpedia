-- Prove2me | Theorems.hex_bc.hex_ad.Thm_GlobalTheory_GoodCharsCompare_torus_coef_ne
-- name    : GlobalTheory.GoodCharsCompare.torus_coef_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:48.161829+00:00
-- url     : https://prove2.me/theorems/bcadb95f-ec07-5ea4-9125-292cd8c42237
-- title:
--   Good Chars Compare: torus coef ne
-- statement:
--   The Good Chars Compare construction uses the torus coef ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L413-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L413-L418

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

theorem GlobalTheory.GoodCharsCompare.torus_coef_ne {d e : ℕ} (he : 0 < e) :
    ((-1 : ℂ) ^ (d - d / e) * ∏ i ∈ Finset.Ico 1 (d / e), ((g : ℂ) ^ (e * i) - 1)) ≠ 0 := by sorry
