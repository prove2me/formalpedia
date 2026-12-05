-- Prove2me | Theorems.hex_6b.hex_c6.Thm_WeilConjectures_PoincareDuality_TraceFK_geometryQfOpen_exists_flat_quasiFinite_away
-- name    : WeilConjectures.PoincareDuality.TraceFK.geometryQfOpen_exists_flat_quasiFinite_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:11.279167+00:00
-- url     : https://prove2.me/theorems/6bc62efc-d170-509f-96a4-1f088214b8c9
-- title:
--   Flat quasi-finite neighbourhoods
-- statement:
--   Let $B$ be of finite type over a noetherian $A$ and $q$ a prime of $B$ with $B_q$ flat over $A$ and $B$ quasi-finite at $q$. There is $u\notin q$ with $B_u$ flat and quasi-finite over $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.PoincareDuality.TraceFK.geometryQfOpen_exists_flat_quasiFinite_away
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B]
    (q : PrimeSpectrum B) (hflat : Module.Flat A (Localization.AtPrime q.asIdeal))
    [Algebra.QuasiFiniteAt A q.asIdeal] :
    ∃ u : B, u ∉ q.asIdeal ∧ Module.Flat A (Localization.Away u) ∧
      Algebra.QuasiFinite A (Localization.Away u) := by sorry
