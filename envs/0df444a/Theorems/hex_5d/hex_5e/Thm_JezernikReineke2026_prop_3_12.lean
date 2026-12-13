-- Prove2me | Theorems.hex_5d.hex_5e.Thm_JezernikReineke2026_prop_3_12
-- name    : JezernikReineke2026.prop_3_12
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:15.341269+00:00
-- url     : https://prove2.me/theorems/5d5e858e-0c7e-506b-9087-923718cf71eb
-- title:
--   Proposition 3.12 (second moment): E X(X - 1) <= lambda_q^2 + o(1)
-- statement:
--   With d = F_{2j}, r = F_{2j-2}, n = 2d: for every delta > 0, eventually E X(X - 1) <= lambda_q^2 + delta.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, Proposition 3.12

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem prop_3_12 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∀ δ > 0, ∀ᶠ j in Filter.atTop,
      mean F 2 (2 * Nat.fib (2 * j))
          (fun T => (numWitnesses F T (Nat.fib (2 * j)) (Nat.fib (2 * j - 2)) : ℝ) *
            ((numWitnesses F T (Nat.fib (2 * j)) (Nat.fib (2 * j - 2)) : ℝ) - 1)) ≤
        lam (Fintype.card F) ^ 2 + δ := by
  sorry

end JezernikReineke2026
