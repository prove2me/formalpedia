-- Prove2me | Theorems.hex_89.hex_6f.Thm_QEC_Coding_AlgebraicGeometry_agEvaluation_dual_distance_of_constantAlgebra_eq
-- name    : QEC.Coding.AlgebraicGeometry.agEvaluation_dual_distance_of_constantAlgebra_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T20:18:25.027439+00:00
-- url     : https://prove2.me/theorems/896fb768-9bd4-45dd-88a7-4304b0d215d2
-- title:
--   Algebraic Geometry: ag Evaluation dual distance of constant Algebra eq
-- statement:
--   Designed dual distance is preserved under the same constant-algebra equality.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/ConstantFieldTransport.lean#L45-L60
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/ConstantFieldTransport.lean#L45-L60

import Definitions.hex_03.hex_8d.Def_QEC_Coding_AlgebraicGeometry_Codes_CodeDuality
import Definitions.hex_b4.hex_7b.Def_QEC_Coding_AlgebraicGeometry_Codes_ResiduePairing
import Definitions.hex_e9.hex_f9.Def_QEC_Coding_AlgebraicGeometry_Codes_EvaluationInterpolation
import Definitions.hex_4e.hex_ec.Def_QEC_Coding_AlgebraicGeometry_Codes_ConstantFieldTransport
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
noncomputable section
variable (k F : Type*) [Field k] [Fintype k] [Field F]
variable [π : Algebra (Polynomial k) F] [ρ : Algebra (RatFunc k) F]
variable [τ : IsScalarTower (Polynomial k) (RatFunc k) F]
variable [φ : _root_.FunctionField k F] [s : Algebra.IsSeparable (RatFunc k) F]
variable [κ : Algebra k F]
variable [@IsFullConstantField k F _ _ (@AffinePlace.constantAlgebra k F _ _ π)]
variable {ι : Type*} [Fintype ι]

theorem QEC.Coding.AlgebraicGeometry.agEvaluation_dual_distance_of_constantAlgebra_eq
    [Nonempty ι] [DecidableEq k] [DecidableEq ι]
    (hκ : κ = @AffinePlace.constantAlgebra k F _ _ π)
    (G : Divisor (GlobalPlace k F)) (Q : ι → RationalPlace k F)
    (hQ : Function.Injective fun j => (Q j).place)
    (hG : ∀ j, G (Q j).place = 0)
    (hlarge : 2 * (GlobalPlace.functionFieldGenus
      (π := π) (ρ := ρ) (τ := τ) (φ := φ) (s := s) k F : ℤ) - 1 ≤
        Divisor.degree GlobalPlace.residueDegree G)
    (hsmall : Divisor.degree GlobalPlace.residueDegree G < Fintype.card ι) :
    (Int.toNat (Divisor.degree GlobalPlace.residueDegree G + 2 -
      2 * (GlobalPlace.functionFieldGenus
        (π := π) (ρ := ρ) (τ := τ) (φ := φ) (s := s) k F : ℤ)) : WithTop ℕ) ≤
      HypergraphProduct.extendedMinimumDistance (agEvaluationCode G Q hG).dual := by sorry
