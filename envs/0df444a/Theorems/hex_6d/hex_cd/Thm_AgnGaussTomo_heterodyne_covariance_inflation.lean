-- Prove2me | Theorems.hex_6d.hex_cd.Thm_AgnGaussTomo_heterodyne_covariance_inflation
-- name    : AgnGaussTomo.heterodyne_covariance_inflation
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T20:57:06.817928+00:00
-- url     : https://prove2.me/theorems/6dcd3118-6131-5f40-9a0d-8258c8bb3508
-- title:
--   Inflating a robust heterodyne covariance estimate (Eq. 93)
-- statement:
--   Let $V$ be a real square matrix such that $C=(V+I)/2$ is positive definite. Suppose a symmetric estimate $U$ satisfies $\lVert C^{-1/2}UC^{-1/2}-I\rVert_F\leq\zeta<1$. The inflated covariance $\widehat V=2U/(1-\zeta)-I$ then obeys $0\preceq \widehat V-V\preceq [2\zeta/(1-\zeta)](V+I)$. This is the deterministic step that turns the relative-error guarantee of a classical robust covariance estimator into the hypothesis used in Williamson unsqueezing.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, STOC 2027 submission #1480, Appendix A.2.1, printed p. 69 (PDF p. 72), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1480.pdf . Equation (93), with the upper bound expressed in terms of V+I. The matrix bound is stated on an arbitrary finite real coordinate set.

import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace AgnGaussTomo

theorem heterodyne_covariance_inflation {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U : Matrix ι ι ℝ) (ζ : ℝ) (hζlt : ζ < 1)
    (hsymm : U.transpose = U)
    (hCov : ((1 / 2 : ℝ) • (V + 1)).PosDef)
    (herr : frobNorm ((CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ * U *
      (CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ - 1) ≤ ζ) :
    let Vhat := (2 / (1 - ζ)) • U - 1
    (Vhat - V).PosSemidef ∧
      ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef := by sorry

end AgnGaussTomo
