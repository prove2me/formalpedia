-- Prove2me | Theorems.hex_93.hex_fe.Thm_GlobalTheory_T_eq_adjoint_apply_of_weightedQuadraticSum_polar
-- name    : GlobalTheory.T.eq_adjoint_apply_of_weightedQuadraticSum_polar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:11:12.335326+00:00
-- url     : https://prove2.me/theorems/93fe0d24-3e89-592d-a0e4-db5981efc20a
-- title:
--   T: eq adjoint apply of weighted Quadratic Sum polar
-- statement:
--   The T construction uses the eq adjoint apply of weighted Quadratic Sum polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAdjointApplyOfWeightedQuadraticSumPolarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAdjointApplyOfWeightedQuadraticSumPolarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdjointApplyOfWeightedQuadraticSumPolar
import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdjointApplyOfWeightedQuadraticSumPolarStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_adjoint_apply_of_weightedQuadraticSum_polar : ∀ (W : Matrix (Fin 8) (Fin 8) ℤ), PosW W → ∀ (X₀ : Type) [AddCommGroup X₀] (β : LinearMap.BilinForm ℤ X₀), (∀ a b, β a b = β b a) → (∀ a, a ≠ 0 → 0 < β a a) → ∀ (E E' : Matrix (Fin 8) (Fin 8) ℤ), (W + W.transpose) * E' = E.transpose * (W + W.transpose) → ∀ z z' : Fin 8 → X₀, (∀ y : Fin 8 → X₀, qW W β ((fun a => ∑ b, E a b • y b) + z) - qW W β (fun a => ∑ b, E a b • y b) - qW W β z = qW W β (y + z') - qW W β y - qW W β z') → z' = fun a => ∑ b, E' a b • z b := by sorry
