-- Prove2me | Theorems.hex_7e.hex_70.Thm_WeilConjectures_CurveTrace_finite_H_const_one
-- name    : WeilConjectures.CurveTrace.finite_H_const_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:43.828303+00:00
-- url     : https://prove2.me/theorems/7e702b75-96ee-5920-9c9e-ccc941f4152c
-- title:
--   $H^1$ of a curve with finite constant coefficients is finite
-- statement:
--   Let $X$ be an integral scheme (universe $0$), $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$ with $k$ algebraically closed, and $n\ne0$ invertible in $k$. Then $H^1(X_{ét},\mathbb Z/n)$ is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
include c hn

theorem WeilConjectures.CurveTrace.finite_H_const_one : Finite ((const X (zmodAb.{0} n)).H 1) := by sorry
