-- Prove2me | Theorems.hex_91.hex_f5.Thm_WeilConjectures_CurveTrace_finite_Hc
-- name    : WeilConjectures.CurveTrace.finite_Hc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:18:01.91665+00:00
-- url     : https://prove2.me/theorems/91f5776f-aeae-5325-978c-f64903df94d6
-- title:
--   Compactly supported cohomology of an open curve with $\mathbb Z/n$ coefficients is finite
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed, $i:Z\to X$ a closed immersion with $Z$ finite over $k$ and $n\ne0$ invertible in $k$. For every $q$, $H^q(X,j_!j^{*}\mathbb Z/n)$ is finite, $j$ the open complement of $Z$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.6 (tag 0GJA): the statements of Situation 83.1 hold for $F$ iff they hold for $j_!j^{-1}F$, $j$ a dense open immersion, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
include c hn

theorem WeilConjectures.CurveTrace.finite_Hc (q : ℕ) : Finite (Hc i (const X (zmodAb.{0} n)) q) := by sorry
