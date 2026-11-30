-- Prove2me | Theorems.hex_a1.hex_53.Thm_QEC_Coding_AlgebraicGeometry_DirectRelNormCoefficient_direct_relNorm_span_coefficient_eq_sum_primesOver
-- name    : QEC.Coding.AlgebraicGeometry.DirectRelNormCoefficient.direct_relNorm_span_coefficient_eq_sum_primesOver
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:45:35.177205+00:00
-- url     : https://prove2.me/theorems/a153e5a9-6712-461c-bcdd-a1787e2fc3a4
-- title:
--   Direct Rel Norm Coefficient: direct rel Norm span coefficient eq sum primes Over
-- statement:
--   Requested direct-chart principal-ideal coefficient identity.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Divisors/DirectRelNormCoefficient.lean#L197-L207
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Divisors/DirectRelNormCoefficient.lean#L197-L207

import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_c5.hex_15.Def_QEC_Coding_AlgebraicGeometry_Divisors_DirectNormCount
import Definitions.hex_99.hex_3e.Def_QEC_Coding_AlgebraicGeometry_Divisors_SeparableNormalCover
import Definitions.hex_5d.hex_37.Def_QEC_Coding_AlgebraicGeometry_Divisors_DirectRelNormCoefficient
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.DirectRelNormCoefficient
open scoped BigOperators Polynomial RatFunc nonZeroDivisors
open UniqueFactorizationMonoid
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
local notation3 "R" => k[X]
local notation3 "B" => directRingOfIntegers k F
attribute [local instance] QEC.Coding.AlgebraicGeometry.DirectRelNormCoefficient.directRelNormCoefficient_isTorsionFree
attribute [local instance] directRelNormCoefficient_isTorsionFree

theorem QEC.Coding.AlgebraicGeometry.DirectRelNormCoefficient.direct_relNorm_span_coefficient_eq_sum_primesOver (x : B) (hx : x ≠ 0)
    (p : Ideal R) [p.IsMaximal] (hp0 : p ≠ ⊥) :
    Multiset.count p
        (normalizedFactors (Ideal.relNorm R (Ideal.span ({x} : Set B)))) =
      ∑ P ∈ IsDedekindDomain.primesOverFinset p B,
        p.inertiaDeg' P *
          Multiset.count P (normalizedFactors (Ideal.span ({x} : Set B))) := by sorry
