-- Prove2me | Theorems.hex_5b.hex_49.Thm_GlobalTheory_Poinc_eq_adjoint_apply_of_qW_polar
-- name    : GlobalTheory.Poinc.eq_adjoint_apply_of_qW_polar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:53:21.261868+00:00
-- url     : https://prove2.me/theorems/5b497412-fabb-5274-b666-2116f2da6d2a
-- title:
--   Poinc: eq adjoint apply of q W polar
-- statement:
--   The Poinc construction uses the eq adjoint apply of q W polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAdjointApplyOfWeightedQuadraticSumPolar.lean#L18-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqAdjointApplyOfWeightedQuadraticSumPolar.lean#L18-L60

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdjointApplyOfWeightedQuadraticSumPolar
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Poinc Matrix
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.eq_adjoint_apply_of_qW_polar (W : Matrix (Fin 8) (Fin 8) ℤ) (hW : PosW W) (X₀ : Type) [AddCommGroup X₀]
    (β : LinearMap.BilinForm ℤ X₀) (hβ : ∀ a b, β a b = β b a) (hpos : ∀ a, a ≠ 0 → 0 < β a a)
    (E E' : Matrix (Fin 8) (Fin 8) ℤ) (hE : (W + W.transpose) * E' = E.transpose * (W + W.transpose))
    (z z' : Fin 8 → X₀)
    (h : ∀ y : Fin 8 → X₀, qW W β ((fun a => ∑ b, E a b • y b) + z) - qW W β (fun a => ∑ b, E a b • y b) - qW W β z =
      qW W β (y + z') - qW W β y - qW W β z') :
    z' = fun a => ∑ b, E' a b • z b := by sorry
