-- Prove2me | Theorems.hex_c1.hex_1b.Thm_HyperbolicImmersion_isometric_immersion_derivative_injective
-- name    : HyperbolicImmersion.isometric_immersion_derivative_injective
-- status  : Proved
-- author  : @LG
-- created : 2026-12-14T16:32:57.593604+00:00
-- url     : https://prove2.me/theorems/c11b4fb6-0641-54ba-ab3b-9d027a5c89a6
-- title:
--   Structure — isometry forces an immersion
-- statement:
--   The metric-preservation condition forces the derivative Df(p) to be injective at every p in U (if Df(p)v=0 then (v.1^2+v.2^2)/p.2^2=0, so v=0 since p.2>0). Hence a smooth isometric map is automatically an immersion. A provable structural fact.
-- source:
--   https://lefttosolve.com/p/isometric-immersion-hyperbolic-plane-r4 ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/isometric-immersion-hyperbolic-plane-r4.lean

import Mathlib
import Definitions.hex_e2.hex_e9.Def_HyperbolicImmersion_Defs

namespace HyperbolicImmersion
open scoped ContDiff
theorem isometric_immersion_derivative_injective (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4))
    (hf : IsSmoothIsometricImmersion f) (p : ℝ × ℝ) (hp : p ∈ upperHalfPlane) :
    Function.Injective (fderiv ℝ f p) := by sorry
end HyperbolicImmersion
