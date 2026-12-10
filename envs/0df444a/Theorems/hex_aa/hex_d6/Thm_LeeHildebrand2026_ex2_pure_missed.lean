-- Prove2me | Theorems.hex_aa.hex_d6.Thm_LeeHildebrand2026_ex2_pure_missed
-- name    : LeeHildebrand2026.ex2_pure_missed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:38.508721+00:00
-- url     : https://prove2.me/theorems/aad67bf7-ff07-5d92-9a63-4bf2ce053c60
-- title:
--   Example 2: the pure equilibrium (t2, t2) is missed
-- statement:
--   The pure equilibrium (t2, t2) is not an equilibrium of the sampled game on {t0, t1} x X^2, because it uses the unsampled t2 of player 1.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.1, Example ex:pure

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex2_pure_missed :
    ¬ IsSampledNash ex2A ex2B {0, 1} Finset.univ ![0, 0, 1] ![0, 0, 1] := by sorry

end LeeHildebrand2026
