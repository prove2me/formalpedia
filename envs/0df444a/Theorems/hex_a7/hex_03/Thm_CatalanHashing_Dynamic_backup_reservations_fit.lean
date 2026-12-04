-- Prove2me | Theorems.hex_a7.hex_03.Thm_CatalanHashing_Dynamic_backup_reservations_fit
-- name    : CatalanHashing.Dynamic.backup_reservations_fit
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T16:06:03.629247+00:00
-- url     : https://prove2.me/theorems/a7033876-6f45-5e1a-9119-d4940d77eb07
-- title:
--   All dyadic backup reservations fit at low load
-- statement:
--   Consider a cyclic backup array of $G=2^K$ words. For size class $i$, reserve an initial dyadic density $2^{-d_i}$, with total reserve at most $1/8$. An entry in class $i$ consumes one chunk in that class's current level. A full half-occupied level triggers a further buddy allocation at twice the density, subject to dyadic rounding. For a chronological list of requests $i_1,\ldots,i_t$ satisfying $64\sum_j 2^{i_j}\leq G$, every request succeeds. The reachable buddy state occupies at most half the array, and every assigned level has a valid phase and uses at most half its chunks.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Sections 6 and 8 and Appendix C. https://arxiv.org/html/2611.05235v1#S6

import Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
open scoped BigOperators

namespace CatalanHashing.Dynamic
open BackupLevels

/-- Dynamic doubling of all backup size classes always succeeds under the
low-load window bound, including the rounded minimum block of each class. -/
theorem backup_reservations_fit (K : ℕ) (base : ℕ → ℕ)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (requests : List ℕ) (paid : 64*(requests.map (fun i => (2:ℕ)^i)).sum ≤ 2^K) :
    ∃ ls : List Level,
      requests.foldlM (fun prev c => (reserve K base c prev).map Prod.fst) []=some ls ∧
      BuddyReachable K (allocator K ls) ∧ (allocator K ls).allocatedDensity ≤ 1/2 ∧
      ∀ l ∈ ls, 1≤l.used ∧ 2*l.used ≤ l.chunks K ∧ l.phase<l.stride := by sorry

end CatalanHashing.Dynamic
