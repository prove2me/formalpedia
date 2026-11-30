-- Prove2me | Theorems.hex_d0.hex_e2.Thm_QEC_Coding_AlgebraicGeometry_AffinePlace_affinePrincipalDivisor_mul
-- name    : QEC.Coding.AlgebraicGeometry.AffinePlace.affinePrincipalDivisor_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:12:25.494881+00:00
-- url     : https://prove2.me/theorems/d0e2a3f8-08ff-45df-9370-5676b50886fa
-- title:
--   Affine Place: affine Principal Divisor mul
-- statement:
--   Affine principal divisors add under multiplication of nonzero functions.
--   This identity is restricted to the selected affine carrier.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Divisors/AffinePrincipalDivisor.lean#L103-L112
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Divisors/AffinePrincipalDivisor.lean#L103-L112

import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.Factorization
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
import Definitions.hex_48.hex_29.Def_QEC_Coding_AlgebraicGeometry_Divisors_Divisor
import Definitions.hex_45.hex_e8.Def_QEC_Coding_AlgebraicGeometry_Divisors_AffinePrincipalDivisor
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero nonZeroDivisors
open QEC.Coding.AlgebraicGeometry.AffinePlace
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.AffinePlace._p2m_local_instance_63657f3d4b_35

theorem QEC.Coding.AlgebraicGeometry.AffinePlace.affinePrincipalDivisor_mul (f g : Fˣ) :
    affinePrincipalDivisor k F (f * g) =
      affinePrincipalDivisor k F f + affinePrincipalDivisor k F g := by sorry
