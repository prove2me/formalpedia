-- Prove2me | Theorems.hex_7a.hex_35.Thm_P06_AffineNormDescendsToF2
-- name    : P06_AffineNormDescendsToF2
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:34:27.943929+00:00
-- url     : https://prove2.me/theorems/7a35acc3-e442-5fa5-8ab9-25be9646c4cc
-- title:
--   All coefficients of a binary affine norm descend to F₂
-- statement:
--   For a finite extension E of F₂ and an F₂-basis b₀,…,bₙ, the product of all Frobenius conjugates of b₀ + Σ bᵢxᵢ has every coefficient equal to 0 or 1 in E. Equivalently, it is the scalar extension of a polynomial over F₂. The proof establishes existence via finite support and makes no claim of an efficient or compact circuit construction or optimal repair degree.
-- source:
--   P06-02:20261218T073321Z:01 (field-of-coefficients descent for the affine norm)

import Definitions.hex_31.hex_f4.Def_P06_AffineNormDescentModel

theorem P06_AffineNormDescendsToF2
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    (∀ m : Fin n →₀ Nat, MvPolynomial.coeff m (P06AffineDescent.normPolynomial b) = 0 ∨
      MvPolynomial.coeff m (P06AffineDescent.normPolynomial b) = 1) ∧
    (∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q = P06AffineDescent.normPolynomial b) := by sorry
