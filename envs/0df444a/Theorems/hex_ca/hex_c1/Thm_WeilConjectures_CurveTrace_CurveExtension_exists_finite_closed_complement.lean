-- Prove2me | Theorems.hex_ca.hex_c1.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_closed_complement
-- name    : WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:41.00094+00:00
-- url     : https://prove2.me/theorems/cac1788a-6a7f-5664-a0f8-8aa41b6bdcf6
-- title:
--   The complement of a nonempty open of a proper curve is finite
-- statement:
--   Let $X$ be integral (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$. For a nonempty open $U\subseteq X$ there is a closed immersion $i:Z\to X$ with image $X\setminus U$ and $Z$ finite over $k$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]

theorem WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (U : X.Opens) (hU : Nonempty U) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧
      Set.range i = (U : Set X)ᶜ ∧ IsFinite (i ≫ c) := by sorry
