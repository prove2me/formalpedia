-- Prove2me | Theorems.hex_bf.hex_f0.Thm_CaiZhuInfo_Matrix_average_error_le_of_pointwise
-- name    : CaiZhuInfo.Matrix.average_error_le_of_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:57.234519+00:00
-- url     : https://prove2.me/theorems/bff0f5f5-867e-4bc4-95a7-74adad229bb1
-- title:
--   Pointwise error bounds average error
-- statement:
--   Let $\Pi$ be a finite interactive protocol on finite input sets $\mathcal X,\mathcal Y$ (with discrete $\sigma$-algebras), $f:\mathcal X\times\mathcal Y\to\mathcal Z$ a target function and $\varepsilon\in\mathbb R$. If for every fixed input pair $(x,y)$
--   $$\Pr_{\text{tapes}}[\hat f(x,y)\ne f(x,y)]\le\varepsilon,$$
--   then for every input law $\mu$ the average error satisfies
--   $$\Pr_{(X,Y)\sim\mu,\ \text{tapes}}[\hat f(X,Y)\ne f(X,Y)]\le\varepsilon .$$
--
--   The average error is the $\mu$-average of the pointwise errors, since the inputs are independent of all randomness tapes. Consequently every protocol meeting the pointwise-error constraint also meets the average-error constraint.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, §1.1 p.2 (error conventions) and proof of Theorem 1.2, p.23: pointwise-error protocols satisfy the average-error constraint

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem average_error_le_of_pointwise {X Y Z : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) (ε : ℝ)
    (h : ∀ x y, P.pointwiseError f x y ≤ ε) :
    P.averageError μ f ≤ ε := by sorry

end CaiZhuInfo.Matrix
