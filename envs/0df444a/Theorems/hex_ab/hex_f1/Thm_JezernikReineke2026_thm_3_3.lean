-- Prove2me | Theorems.hex_ab.hex_f1.Thm_JezernikReineke2026_thm_3_3
-- name    : JezernikReineke2026.thm_3_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:56:24.166934+00:00
-- url     : https://prove2.me/theorems/abf1a6ed-f24d-5bac-9889-229a61bff8fa
-- title:
--   Theorem 3.3: random tuples are (eps_opt - eta)-expanders with high probability
-- statement:
--   Let k >= 2 and eta > 0. The probability that a uniformly random k-tuple in Mat_n(F_q) is not an (eps_opt - eta)-dimension expander tends to 0 as n tends to infinity.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.2, Theorem 3.3

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem thm_3_3 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : 2 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    Filter.Tendsto (fun n => failProb F k n (epsOpt k - η)) Filter.atTop (nhds 0) := by
  sorry

end JezernikReineke2026
