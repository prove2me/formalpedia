-- Prove2me | Theorems.hex_cf.hex_c3.Thm_D1Bound5_mixed_offDiagonal_first
-- name    : D1Bound5.mixed_offDiagonal_first
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T22:29:11.633226+00:00
-- url     : https://prove2.me/theorems/cfc35991-311e-4439-a6a0-8078dcc91dd9
-- title:
--   Mixed off Diagonal first
-- statement:
--   First-row off-diagonal cofactor bound with three loose and three tight radii.
-- source:
--   D1Bound5/MixedAdjugateScalarBound.lean, lines 189-209, SHA-256 49eb841683fd0e7279ce3834daa64c9419ba6b50d0b8860f85374b8a0264de2d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Util.CollectAxioms
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section
open scoped Matrix.Norms.L2Operator
open Matrix

namespace D1Bound5







end D1Bound5


namespace D1Bound5




theorem _root_.D1Bound5.mixed_offDiagonal_first (x y z u v w : ℂ)
    (hx : ‖x-(1/2 : ℂ)‖ < (1/18 : ℝ))
    (hy : ‖y-(1/2 : ℂ)‖ < (1/18 : ℝ))
    (hz : ‖z-(1/2 : ℂ)‖ < (1/18 : ℝ))
    (hu : ‖u-(1/2 : ℂ)‖ < (1/64 : ℝ))
    (hv : ‖v-(1/2 : ℂ)‖ < (1/64 : ℝ))
    (hw : ‖w-(1/2 : ℂ)‖ < (1/64 : ℝ)) :
    ‖w^2*x-w*z*u-w*y*v+(1/8 : ℂ)‖ < (53/1000 : ℝ) := by sorry



end D1Bound5
end
