-- Prove2me | Theorems.hex_b9.hex_b5.Thm_GlobalTheory_T_polarization_functional_vanishes_on_monomial
-- name    : GlobalTheory.T.polarization_functional_vanishes_on_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:34:56.580069+00:00
-- url     : https://prove2.me/theorems/b9b5e56d-d030-5e29-9038-b6e0992bea94
-- title:
--   T: polarization functional vanishes on monomial
-- statement:
--   The T construction uses the polarization functional vanishes on monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomial
import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_83.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polarization_functional_vanishes_on_monomial : ∀ (D : ℕ) (Ψ : MvPolynomial (Fin D) ℝ →ₗ[ℝ] ℝ) (j : Fin D), (∀ n : Fin D → ℤ, Ψ (lin (fun i => (n i : ℝ)) ^ D) = Ψ (lin (fun i => (Function.update n j 0 i : ℝ)) ^ D)) → Ψ (∏ k, MvPolynomial.X k) = 0 := by sorry
