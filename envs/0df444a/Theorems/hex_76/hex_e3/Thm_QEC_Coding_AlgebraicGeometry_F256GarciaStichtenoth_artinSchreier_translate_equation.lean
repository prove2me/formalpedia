-- Prove2me | Theorems.hex_76.hex_e3.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_artinSchreier_translate_equation
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.artinSchreier_translate_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:05:46.116205+00:00
-- url     : https://prove2.me/theorems/76e32f05-af25-4e82-8220-7ccd4306f3a9
-- title:
--   F256 Garcia Stichtenoth: artin Schreier translate equation
-- statement:
--   Translating one Artin--Schreier coordinate by the lifted square root gives
--   the literal transformed right-hand side from the local compositum proof.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/ArtinSchreierCancellation.lean#L195-L212
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/ArtinSchreierCancellation.lean#L195-L212

import Mathlib.FieldTheory.Perfect
import Definitions.hex_45.hex_83.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticRefinement
import Definitions.hex_2d.hex_b1.Def_QEC_Coding_AlgebraicGeometry_Places_TwoChartGlobalPlace
import Definitions.hex_bd.hex_3f.Def_QEC_Coding_AlgebraicGeometry_Towers_ArtinSchreierCancellation
set_option autoImplicit false
open scoped Polynomial RatFunc WithZero
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]
variable [Algebra (Polynomial F256) K] [Algebra (RatFunc F256) K]
variable [IsScalarTower (Polynomial F256) (RatFunc F256) K]
variable [_root_.FunctionField F256 K]
variable [Algebra.IsSeparable (RatFunc F256) K]

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.artinSchreier_translate_equation
    {L : Type*} [Field L] [CharP L 2]
    (x₁ x₂ z₁ z₂ u w : L)
    (hx₁ : x₁ ^ 2 + x₁ = z₁)
    (hx₂ : x₂ ^ 2 + x₂ = z₂)
    (hz₂ : z₂ = z₁ * (u ^ 2 + w)) :
    (x₂ - u * x₁) ^ 2 + (x₂ - u * x₁) =
      (u - u ^ 2) * x₁ + z₁ * w := by sorry
