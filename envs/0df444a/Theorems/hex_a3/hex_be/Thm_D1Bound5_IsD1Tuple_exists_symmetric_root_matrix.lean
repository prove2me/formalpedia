-- Prove2me | Theorems.hex_a3.hex_be.Thm_D1Bound5_IsD1Tuple_exists_symmetric_root_matrix
-- name    : D1Bound5.IsD1Tuple.exists_symmetric_root_matrix
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:06:45.171873+00:00
-- url     : https://prove2.me/theorems/a3be40b1-276c-4b80-b250-ca2e16c982c4
-- title:
--   Is D1Tuple — exists symmetric root matrix
-- statement:
--   Every indexed D(1)-tuple admits a symmetric root matrix over the same original commutative ring. The diagonal is the tuple itself.
-- source:
--   D1Bound5/TupleRootMatrixBridge.lean, lines 44-66, SHA-256 18bf68c70f7461d132ff1bb7a87d58364bb611e213e0471f018bd1b883568dd6. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple

section
open scoped NumberField
open Module

namespace D1Bound5










theorem _root_.D1Bound5.IsD1Tuple.exists_symmetric_root_matrix {R : Type*} [CommRing R]
    {n : ℕ} (t : Fin n → R) (ht : IsD1Tuple t) :
    ∃ M : Matrix (Fin n) (Fin n) R,
      (∀ i, M i i = t i) ∧
      (∀ i j, M i j = M j i) ∧
      (∀ i j, i ≠ j → (M i j)^2 = t i * t j + 1) := by sorry



end D1Bound5
end
