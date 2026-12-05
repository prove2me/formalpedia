-- Prove2me | Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
-- name    : WeilConjectures.PoincareDuality.AcycLocal.isDomain_tHens
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:37.150697+00:00
-- url     : https://prove2.me/theorems/656050ef-b3eb-523a-8271-2756efdf5f1b
-- title:
--   The henselization along (I, X) of a noetherian domain is a domain
-- statement:
--   For $A$ a noetherian domain henselian along $I$, the henselization of $A[X]$ along $(I,X)$ is a domain.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
variable (A : Type) [CommRing A] (I : Ideal A)
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.PoincareDuality.AcycLocal.isDomain_tHens [IsNoetherianRing A] [IsDomain A] [HenselianRing A I] :
    IsDomain (THens A I) := by sorry
