-- Prove2me | Theorems.hex_9a.hex_2c.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_isConstructible_support
-- name    : WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_support
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:00:04.423488+00:00
-- url     : https://prove2.me/theorems/9a2c4ff2-ea28-5a38-b56d-6346c0f2e3ad
-- title:
--   The support of a constructible sheaf is constructible
-- statement:
--   On a noetherian $S$, the support of a constructible torsion sheaf is constructible.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_d3.Def_WeilConjectures_PoincareDuality_FundSuccOneNbhd

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSuccOneNbhd
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace
variable {S : Scheme.{0}}

theorem WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_support [NoetherianSpace S] {M : SmallEtaleAbelianSheaf S}
    (hM : IsConstructibleTorsion M) : IsConstructible (support M) := by sorry
