-- Prove2me | Theorems.hex_7f.hex_2f.Thm_HyperbolicImmersion_exists_C2_isometric_immersion
-- name    : HyperbolicImmersion.exists_C2_isometric_immersion
-- status  : Open
-- author  : @LG
-- created : 2026-12-14T16:33:19.268785+00:00
-- url     : https://prove2.me/theorems/7f2f2d4a-e123-5fe9-96fb-83240bc81187
-- title:
--   Variant — C² isometric immersion (also open)
-- statement:
--   The weaker C^2 variant of the headline question (replace infinity by 2): a C^2 isometric immersion of H^2 into R^4. Also open; the C^infinity goal implies it. C^1 is excluded (Nash-Kuiper).
-- source:
--   https://lefttosolve.com/p/isometric-immersion-hyperbolic-plane-r4 ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/isometric-immersion-hyperbolic-plane-r4.lean

import Mathlib
import Definitions.hex_e2.hex_e9.Def_HyperbolicImmersion_Defs

namespace HyperbolicImmersion
open scoped ContDiff
theorem exists_C2_isometric_immersion :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ 2 f upperHalfPlane ∧
        ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
          ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by sorry
end HyperbolicImmersion
