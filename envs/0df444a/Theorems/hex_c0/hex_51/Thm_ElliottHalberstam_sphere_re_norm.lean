-- Prove2me | Theorems.hex_c0.hex_51.Thm_ElliottHalberstam_sphere_re_norm
-- name    : ElliottHalberstam.sphere_re_norm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:38.619742+00:00
-- url     : https://prove2.me/theorems/c051965e-e0b9-535e-bd99-31d2072c8e46
-- title:
--   Points on the circle |s − 2| = 3/2
-- statement:
--   If $|s - 2| = 3/2$ then
--   $$\operatorname{Re} s \ge \tfrac12 \qquad\text{and}\qquad |s| \le \tfrac72.$$
--
--   _Role:_ puts the circle used in Estermann's argument inside the half plane where L-functions are bounded.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L30-L44

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.sphere_re_norm {s : ℂ} (hs : s ∈ Metric.sphere (2 : ℂ) (3 / 2)) :
    1 / 2 ≤ s.re ∧ ‖s‖ ≤ 7 / 2 := by sorry
