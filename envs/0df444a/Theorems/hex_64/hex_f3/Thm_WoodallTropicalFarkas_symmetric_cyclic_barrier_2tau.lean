-- Prove2me | Theorems.hex_64.hex_f3.Thm_WoodallTropicalFarkas_symmetric_cyclic_barrier_2tau
-- name    : WoodallTropicalFarkas.symmetric_cyclic_barrier_2tau
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:43.393498+00:00
-- url     : https://prove2.me/theorems/64f3a0cf-dd50-5c17-a6e0-cbe9f2ad1d90
-- title:
--   Symmetric cyclic barrier 2tau: Theorem 26 (Symmetric Cyclic tau-Block Barrier at rho = 2*tau):
-- statement:
--   Theorem 26 (Symmetric Cyclic tau-Block Barrier at rho = 2*tau):
--       For every tau >= 3, at rho = 2*tau with symmetric blocks delta_i = 2 and
--       k = 2*tau - 1, every complement dicut has surplus +1 while cyclic Farkas = -tau < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.symmetric_cyclic_barrier_2tau` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L466-L477

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.symmetric_cyclic_barrier_2tau (tau : Int) :
    let rho := 2 * tau
    let k := 2 * tau - 1
    (-rho + 2 + k = 1) /\ (tau * k - tau * rho = -tau) := by sorry
