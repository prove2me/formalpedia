-- Prove2me | Theorems.hex_86.hex_fb.Thm_WeilConjectures_PoincareDuality_AcycLocal_isLocalRing_of_finite_domain
-- name    : WeilConjectures.PoincareDuality.AcycLocal.isLocalRing_of_finite_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:46.168099+00:00
-- url     : https://prove2.me/theorems/86fbf7f9-0220-54cc-a5ab-b10e3bb5b86d
-- title:
--   Finite domains over a henselian local ring are local
-- statement:
--   A domain finite over a henselian local ring is a local ring.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.PoincareDuality.AcycLocal.isLocalRing_of_finite_domain {A₁ B : Type} [CommRing A₁] [HenselianLocalRing A₁] [CommRing B]
    [IsDomain B] [Algebra A₁ B] [Module.Finite A₁ B] : IsLocalRing B := by sorry
