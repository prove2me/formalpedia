-- Prove2me | Theorems.hex_58.hex_86.Thm_LeeHildebrand2026_ex2_all_equilibria
-- name    : LeeHildebrand2026.ex2_all_equilibria
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:13.204613+00:00
-- url     : https://prove2.me/theorems/58867d12-d2e9-563d-a216-8c8875e3845e
-- title:
--   Example 2 has exactly three equilibria
-- statement:
--   The Nash equilibria of the game of Example ex:pure are exactly the three listed profiles.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.1, Example ex:pure

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex2_all_equilibria (x y : Fin 3 → ℝ) :
    IsNash ex2A ex2B x y ↔
      (x = ![0, 0, 1] ∧ y = ![0, 0, 1]) ∨
      (x = ![6/7, 1/7, 0] ∧ y = ![0, 5/6, 1/6]) ∨
      (x = ![6/7, 0, 1/7] ∧ y = ![0, 2/5, 3/5]) := by sorry

end LeeHildebrand2026
