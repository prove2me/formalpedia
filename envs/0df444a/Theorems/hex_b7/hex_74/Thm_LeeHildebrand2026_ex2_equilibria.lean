-- Prove2me | Theorems.hex_b7.hex_74.Thm_LeeHildebrand2026_ex2_equilibria
-- name    : LeeHildebrand2026.ex2_equilibria
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:59.274337+00:00
-- url     : https://prove2.me/theorems/b7740547-37b6-5f8a-af3d-fce123d4dc50
-- title:
--   Example 2: the three equilibria and their payoffs
-- statement:
--   In the 3 x 3 game of Example ex:pure, (t2, t2), (6/7 t0 + 1/7 t1, 5/6 t1 + 1/6 t2) and (6/7 t0 + 1/7 t2, 2/5 t1 + 3/5 t2) are Nash equilibria with payoffs (2,9), (0,2) and (0,3).
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.1, Example ex:pure

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex2_equilibria :
    (IsNash ex2A ex2B ![0, 0, 1] ![0, 0, 1] ∧
      payoff ex2A ![0, 0, 1] ![0, 0, 1] = 2 ∧ payoff ex2B ![0, 0, 1] ![0, 0, 1] = 9) ∧
    (IsNash ex2A ex2B ![6/7, 1/7, 0] ![0, 5/6, 1/6] ∧
      payoff ex2A ![6/7, 1/7, 0] ![0, 5/6, 1/6] = 0 ∧
      payoff ex2B ![6/7, 1/7, 0] ![0, 5/6, 1/6] = 2) ∧
    (IsNash ex2A ex2B ![6/7, 0, 1/7] ![0, 2/5, 3/5] ∧
      payoff ex2A ![6/7, 0, 1/7] ![0, 2/5, 3/5] = 0 ∧
      payoff ex2B ![6/7, 0, 1/7] ![0, 2/5, 3/5] = 3) := by sorry

end LeeHildebrand2026
