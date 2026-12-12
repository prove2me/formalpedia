-- Prove2me | Theorems.hex_4b.hex_21.Thm_AverageSensitivity_edge_recovery_three_half
-- name    : AverageSensitivity.edge_recovery_three_half
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T14:06:50.442293+00:00
-- url     : https://prove2.me/theorems/4b21df07-98f5-50eb-9c4c-e3e7ed5769f3
-- title:
--   Giraudin edge comparison with constant 3/2
-- statement:
--   Let $P$ be an orthogonal projection family on the sign cube grading, block-tridiagonal for each coordinate sign matrix, with the trace normalization $\sum_i \|M_{ii}\|^2$ form. For every sign function $h:\{-1,1\}^n\to\{-1,1\}$,
--
--   $$|\{(x,i):h(x)=h(\mathrm{flip}_i x)\}| \le \tfrac{3}{2}\,\|MH+HM\|_{\mathrm{HS}}^2$$
--
--   where $M$ is the centered grading operator and $H$ the sign matrix of $h$. This is Giraudin's edge comparison with constant $3/2$, the key step improving the average-sensitivity constant from $8/\sqrt{2\pi}$ to $6/\sqrt{2\pi}$ when combined with the finite-range estimate.
-- source:
--   mvp593/math average-sensitivity (Apache-2.0; OAI model OpenAI, coupling Lagdive-Aglave-Damre, integration Anchen0823/Max Petersen).

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_5c.hex_cc.Def_AvgSensBundleCore
open OAI.LeanBlast.GotsmanLinial
set_option autoImplicit false

namespace AverageSensitivity

theorem edge_recovery_three_half {n : ℕ} {P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ} (hP : OrthogonalProjectionFamily P)
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (htotal : hsNormSq (centeredGrading P) = (n : ℝ) * (2 : ℝ) ^ n / 4)
    (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (centeredGrading P * signMatrix h + signMatrix h * centeredGrading P)  := by sorry

end AverageSensitivity
