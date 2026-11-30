-- Prove2me | Theorems.hex_5b.hex_0c.Thm_D1Bound5_finiteA4CutoffWeights_51_valid
-- name    : D1Bound5.finiteA4CutoffWeights_51_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:35:06.830623+00:00
-- url     : https://prove2.me/theorems/5b0c4e32-b82c-450c-b593-9354337ab197
-- title:
--   Finite A4Cutoff Weights 51 valid
-- statement:
--   Auxiliary result `finiteA4CutoffWeights_51_valid` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallA4FixedArithmetic.lean, lines 475-479, SHA-256 5dd4aa68b22d8a4e1c6984770870f955818408707c7af81799468b13acd90c7f. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_2f.hex_b9.Def_D1Bound5_FiniteA4FixedHeight_Definitions
import Definitions.hex_f6.hex_ef.Def_D1Bound5_OneSmallA4FixedArithmetic_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions

section
namespace D1Bound5
open QuadInt

/- Each exact square certificate evaluates the actual divided A4 root
coefficient in the quadratic integer ring before taking its field norm.
It then checks the printed M4 with a strict rational row-sum comparison. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0















































































































































































































theorem _root_.D1Bound5.finiteA4CutoffWeights_51_valid :
    FiniteA4FixedBound oneSmallCutoffRow_51.triple.anchorA
      oneSmallCutoffRow_51.triple.anchorB oneSmallCutoffRow_51.M4
      finiteA4CutoffWeights_51 := by sorry























end D1Bound5
end
