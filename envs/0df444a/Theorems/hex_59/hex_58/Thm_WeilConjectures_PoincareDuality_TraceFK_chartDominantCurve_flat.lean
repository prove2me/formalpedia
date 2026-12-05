-- Prove2me | Theorems.hex_59.hex_58.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDominantCurve_flat
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDominantCurve_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:35.485353+00:00
-- url     : https://prove2.me/theorems/59584c48-e77b-5b72-962c-741ea67b395e
-- title:
--   Dominant maps to a smooth curve are flat
-- statement:
--   A dominant morphism of integral schemes $f:X\to Y$, with $Y$ a smooth curve over a field, is flat.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartDominantCurve_flat {k : Type} [Field k] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (c : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] : Flat f := by sorry
