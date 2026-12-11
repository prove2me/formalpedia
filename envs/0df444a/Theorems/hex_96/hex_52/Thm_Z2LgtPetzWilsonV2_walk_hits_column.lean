-- Prove2me | Theorems.hex_96.hex_52.Thm_Z2LgtPetzWilsonV2_walk_hits_column
-- name    : Z2LgtPetzWilsonV2.walk_hits_column
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:21:29.420293+00:00
-- url     : https://prove2.me/theorems/96529cbe-8da5-510b-8288-66d7a845c4a1
-- title:
--   Walk hits column: Intermediate-value theorem on discrete ladder walks: any walk from x <= k to x >= k
-- statement:
--   Intermediate-value theorem on discrete ladder walks: any walk from x <= k to x >= k
--       must visit some plaquette with exact x-coordinate k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.walk_hits_column` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L197-L221

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.walk_hits_column (Lx k : Nat) :
    ∀ (path : List (Nat × Nat)), LadderWalk Lx path →
      ∀ (a c : Nat × Nat), path.head? = some a → path.getLast? = some c →
        a.1 ≤ k → k ≤ c.1 → ∃ v ∈ path, v.1 = k := by sorry
