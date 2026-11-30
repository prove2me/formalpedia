-- Prove2me | Theorems.hex_aa.hex_d3.Thm_MathlibGap_multivariateGaussian_map_prod_toEuclideanLin
-- name    : MathlibGap.multivariateGaussian_map_prod_toEuclideanLin
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:16.063129+00:00
-- url     : https://prove2.me/theorems/aad3eb68-9fa0-57de-a4cb-2a50a7290bd1
-- title:
--   Linear images of one Gaussian vector are independent when their cross covariance vanishes
-- statement:
--   Let $S$ be a positive semidefinite $n \times n$ matrix. Let $A \in \mathbb{R}^{m \times n}$ and $C \in \mathbb{R}^{p \times n}$ satisfy $ASC^{\mathsf T} = 0$. If $X \sim N_n(0, S)$, then the pair $(AX, CX)$ has the product law:
--
--   $$
--   (AX, CX) \sim N_m(0,\, ASA^{\mathsf T}) \otimes N_p(0,\, CSC^{\mathsf T}).
--   $$

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

theorem multivariateGaussian_map_prod_toEuclideanLin {n m p : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hAC : A * S * Cᵀ = 0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map
        (fun x => (Matrix.toEuclideanLin A x, Matrix.toEuclideanLin C x)) =
      (multivariateGaussian 0 (A * S * Aᵀ)).prod (multivariateGaussian 0 (C * S * Cᵀ)) := by sorry

end MathlibGap
