-- Prove2me | Theorems.hex_4c.hex_c8.Thm_WeilConjectures_CurveTrace_CurveExtension_finite_of_proper_dominant
-- name    : WeilConjectures.CurveTrace.CurveExtension.finite_of_proper_dominant
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:32.817462+00:00
-- url     : https://prove2.me/theorems/4cc81464-dc45-59dc-b867-18658df9876e
-- title:
--   A proper dominant morphism of smooth curves is finite
-- statement:
--   Let $X$, $Y$ be integral and smooth of relative dimension $1$ over a field $k$ (universe $0$), $X$ quasi-compact over $k$. A proper dominant $k$-morphism $f:X\to Y$ is finite.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (d : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 d]
include c d

theorem WeilConjectures.CurveTrace.CurveExtension.finite_of_proper_dominant [QuasiCompact c] (f : X ⟶ Y)
    [IsProper f] [IsDominant f] : IsFinite f := by sorry
