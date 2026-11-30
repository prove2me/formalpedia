-- Prove2me | Theorems.hex_b6.hex_1e.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256ShortenedMultiplicationCode_dimension_eq
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256ShortenedMultiplicationCode_dimension_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:29:41.001227+00:00
-- url     : https://prove2.me/theorems/b61e527e-cca7-4912-af27-3d4892643376
-- title:
--   F256 Garcia Stichtenoth: f256 Shortened Multiplication Code dimension eq
-- statement:
--   The F256 Garcia Stichtenoth construction uses the f256 Shortened Multiplication Code dimension eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/NormalClosureShortening.lean#L140-L159
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/NormalClosureShortening.lean#L140-L159

import Definitions.hex_d0.hex_73.Def_QEC_Coding_AlgebraicGeometry_Codes_NormalClosureEvaluation
import Definitions.hex_62.hex_54.Def_QEC_Coding_AlgebraicGeometry_Codes_EvaluationShortening
import Definitions.hex_c7.hex_a4.Def_QEC_Coding_AlgebraicGeometry_Codes_NormalClosureShortening
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256ShortenedMultiplicationCode_dimension_eq (i : ℕ) :
    Dimension (f256ShortenedMultiplicationCode i) + f256MultiplicationLogicalCount i =
      Dimension (f256MultiplicationCode i) := by sorry
