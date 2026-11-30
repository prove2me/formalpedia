-- Prove2me | Theorems.hex_af.hex_e5.Thm_GlobalTheory_re_form_neg_of_orth_of_sigPosH_eq_one
-- name    : GlobalTheory.re_form_neg_of_orth_of_sigPosH_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:46.318217+00:00
-- url     : https://prove2.me/theorems/afe50f03-7c99-5893-bd0e-e9066c0bd4cf
-- title:
--   Global Theory: re form neg of orth of sig Pos H eq one
-- statement:
--   The Global Theory construction uses the re form neg of orth of sig Pos H eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormNegOnOrthogonalOfPositiveIndexOne.lean#L68-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormNegOnOrthogonalOfPositiveIndexOne.lean#L68-L114

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.re_form_neg_of_orth_of_sigPosH_eq_one : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian), A.det ≠ 0 → sigPosH hA = 1 → ∀ x y : Fin n → ℂ, 0 < (star x ⬝ᵥ A *ᵥ x).re → star x ⬝ᵥ A *ᵥ y = 0 → y ≠ 0 → (star y ⬝ᵥ A *ᵥ y).re < 0 := by sorry
