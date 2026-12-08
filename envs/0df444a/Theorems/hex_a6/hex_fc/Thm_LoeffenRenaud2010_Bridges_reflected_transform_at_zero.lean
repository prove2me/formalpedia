-- Prove2me | Theorems.hex_a6.hex_fc.Thm_LoeffenRenaud2010_Bridges_reflected_transform_at_zero
-- name    : LoeffenRenaud2010.Bridges.reflected_transform_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:54:23.253683+00:00
-- url     : https://prove2.me/theorems/a6fc9a4b-f523-5f29-ad4b-c7cdaa0d514a
-- title:
--   Reflected exponential payoff and its right derivative at zero
-- statement:
--   Evaluate the transform at zero and differentiate using the original exponent and the two scale integral terms.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.reflected_transform_at_zero (A B ψ : ℝ → ℝ) (q wx wb d zA zB m : ℝ)
    (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hA : HasDerivWithinAt A zA (Ici 0) 0)
    (hB : HasDerivWithinAt B zB (Ici 0) 0) :
    (A 0 - wx*((q-ψ 0)*wb+0*B 0)/d = A 0 - wx*(q*wb)/d) ∧
    HasDerivWithinAt
      (fun r : ℝ => A r - wx*((q-ψ r)*wb + r*B r)/d)
      (zA - wx*((-m)*wb+B 0)/d) (Ici 0) 0 := by
  sorry
