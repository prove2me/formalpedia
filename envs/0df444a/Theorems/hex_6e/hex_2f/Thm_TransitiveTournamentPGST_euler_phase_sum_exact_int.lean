-- Prove2me | Theorems.hex_6e.hex_2f.Thm_TransitiveTournamentPGST_euler_phase_sum_exact_int
-- name    : TransitiveTournamentPGST.euler_phase_sum_exact_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:06.393959+00:00
-- url     : https://prove2.me/theorems/6e2f730c-6253-5a67-8642-ffcad6c04f5f
-- title:
--   Euler phase sum exact int: Exact Euler angle-sum phase cancellation identity (Theorem 3.2 Necessity):
-- statement:
--   Exact Euler angle-sum phase cancellation identity (Theorem 3.2 Necessity):
--       For any odd prime q = 2k + 1 and integers a, d, n:
--       sum_{j=0}^{q-1} (a + 2*j*m) - q*(q*a) = q*(q-1)*(m - a),
--       where m = n / q. Multiplying by d gives q*(q-1)*d*(m - a).
--       In particular, m*q*(q-1)*d = n*(q-1)*d is always divisible by 2*n (since q-1 is even!),
--       leaving ONLY -a*q*(q-1)*d mod (2*n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.euler_phase_sum_exact_int` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L193-L201

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.euler_phase_sum_exact_int (q a m : Int) :
    (q * a + m * q * (q - 1)) - q * (q * a) = q * (q - 1) * (m - a) := by sorry
