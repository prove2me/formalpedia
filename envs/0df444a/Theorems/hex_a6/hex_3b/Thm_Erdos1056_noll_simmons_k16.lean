-- Prove2me | Theorems.hex_a6.hex_3b.Thm_Erdos1056_noll_simmons_k16
-- name    : Erdos1056.noll_simmons_k16
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:57.610114+00:00
-- url     : https://prove2.me/theorems/a63be1f3-b88b-5e7d-bebf-fe421729ed9b
-- title:
--   Sixteen congruent factorials below a prime (Noll–Simmons, k = 16)
-- statement:
--   There is a prime $p$ and $q_1 < \dots < q_{16} < p$ with
--   $$q_1! \equiv q_2! \equiv \dots \equiv q_{16}! \pmod p.$$
--   This is the statement inside `erdos_1056.variants.noll_simmons` of Formal Conjectures, for $k = 16$.
--
--   _Reference:_ Noll and Simmons, as reported in Guy A15. Witness: $p = 34614961$, with the 16 values of `factorials_congruent`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset
open Nat

theorem Erdos1056.noll_simmons_k16 :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 16 → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
      ∀ i j : Fin 16, (Q i)! ≡ (Q j)! [MOD p] := by sorry
