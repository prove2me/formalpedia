-- Prove2me | Theorems.hex_75.hex_28.Thm_GlobalTheory_T_bernsteinZelevinskyDerivative_harishChandraProduct
-- name    : GlobalTheory.T.bernsteinZelevinskyDerivative_harishChandraProduct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:09.069154+00:00
-- url     : https://prove2.me/theorems/7528ff27-9481-5871-9c02-192565f04c8a
-- title:
--   T: bernstein Zelevinsky Derivative harish Chandra Product
-- statement:
--   The T construction uses the bernstein Zelevinsky Derivative harish Chandra Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BernsteinZelevinskyDerivativeHarishChandraProducStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BernsteinZelevinskyDerivativeHarishChandraProducStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ce.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProduct
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProducStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bernsteinZelevinskyDerivative_harishChandraProduct : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (L : List (Pc g)) (n i : ℕ), degL L = n → i ≤ n → (∀ p ∈ L, IsCusp p.2 ∧ wh ψ p.2 = 1) → wh ψ (der ψ i (hcL L n)) = (((Finset.univ : Finset (Finset (Fin L.length))).filter (fun I => ∑ j ∈ I, (L.get j).1 = i)).card : ℂ) ∧ wh ψ (hcL L n) = 1 := by sorry
