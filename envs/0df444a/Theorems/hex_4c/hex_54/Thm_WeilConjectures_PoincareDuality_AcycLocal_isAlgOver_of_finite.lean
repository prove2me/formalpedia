-- Prove2me | Theorems.hex_4c.hex_54.Thm_WeilConjectures_PoincareDuality_AcycLocal_isAlgOver_of_finite
-- name    : WeilConjectures.PoincareDuality.AcycLocal.isAlgOver_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:37.138656+00:00
-- url     : https://prove2.me/theorems/4c54ca65-9efd-58f6-b5b9-e41fd6256e2a
-- title:
--   Algebraicity over a ring passes to finite extensions
-- statement:
--   If $K$ is algebraic over $A$ through $\varphi$ (every element times a nonzero image is integral) and $K_1/K$ is finite, then $K_1$ is algebraic over $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.PoincareDuality.AcycLocal.isAlgOver_of_finite {A K K₁ : Type} [CommRing A] [Field K] [Field K₁] [Algebra K K₁]
    [Module.Finite K K₁] (φ : A →+* K) (hφ : IsAlgOver φ) :
    IsAlgOver ((algebraMap K K₁).comp φ) := by sorry
