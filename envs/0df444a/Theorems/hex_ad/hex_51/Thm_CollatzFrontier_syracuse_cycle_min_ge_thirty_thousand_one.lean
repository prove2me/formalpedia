-- Prove2me | Theorems.hex_ad.hex_51.Thm_CollatzFrontier_syracuse_cycle_min_ge_thirty_thousand_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_thirty_thousand_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T12:12:39.963173+00:00
-- url     : https://prove2.me/theorems/ad518d87-939f-562c-a25f-a20420c5ff11
-- title:
--   A nontrivial cycle minimum is at least 30001
-- statement:
--   Finite kernel decisions show every candidate 3 mod 4 below 30001 has a Syracuse trajectory dropping below itself, so a cycle minimum is at least 30001.
-- source:
--   Finite kernel decisions over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 30001: finite kernel decisions exclude every smaller candidate 3 mod 4. -/
theorem syracuse_cycle_min_ge_thirty_thousand_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 30001 ≤ m := by sorry
end CollatzFrontier
