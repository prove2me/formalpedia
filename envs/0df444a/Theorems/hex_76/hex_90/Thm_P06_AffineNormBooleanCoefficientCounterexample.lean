-- Prove2me | Theorems.hex_76.hex_90.Thm_P06_AffineNormBooleanCoefficientCounterexample
-- name    : P06_AffineNormBooleanCoefficientCounterexample
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:33:00.316513+00:00
-- url     : https://prove2.me/theorems/769020b0-eb3c-5d54-95dc-3dbe45b2db7e
-- title:
--   A full-squarefree coefficient need not survive Boolean restriction
-- statement:
--   For every finite extension E of F₂, every F₂-basis b₀,…,bₙ with n positive, and the product of all Frobenius conjugates of b₀ + Σ bᵢxᵢ, the ordinary coefficient of x₁⋯xₙ is 1. Nevertheless this polynomial agrees with the constant polynomial 1 on every Boolean input, while the corresponding ordinary coefficient of that constant polynomial is 0. Hence a nonzero formal squarefree coefficient alone does not establish a Boolean-function degree lower bound. This does not settle optimal compact repair.
-- source:
--   P06-02:20261218T073321Z:01 (Boolean interpretation of the affine norm coefficient)

import Definitions.hex_67.hex_68.Def_P06_AffineNormBooleanModel

theorem P06_AffineNormBooleanCoefficientCounterexample
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (P06AffineBoolean.normPolynomial b) = 1 ∧
    (∀ a : Fin n → Bool, MvPolynomial.eval (P06AffineBoolean.boolValue (E := E) a)
      (P06AffineBoolean.normPolynomial b) =
      MvPolynomial.eval (P06AffineBoolean.boolValue (E := E) a) (1 : MvPolynomial (Fin n) E)) ∧
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (1 : MvPolynomial (Fin n) E) = 0 := by sorry
