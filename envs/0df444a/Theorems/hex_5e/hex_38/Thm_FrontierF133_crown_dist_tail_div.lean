-- Prove2me | Theorems.hex_5e.hex_38.Thm_FrontierF133_crown_dist_tail_div
-- name    : FrontierF133.crown_dist_tail_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:25:06.515792+00:00
-- url     : https://prove2.me/theorems/5e38b3e6-7b66-5384-a197-57f145a3a4f1
-- title:
--   Crown dist tail div: 2. Crown distance tail divisibility: for g in {1, 3}, (2*g) | (6*q)
-- statement:
--   2. Crown distance tail divisibility: for g in {1, 3}, (2*g) | (6*q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.crown_dist_tail_div` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L74-L78

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.crown_dist_tail_div (g q : Nat) (hg : g = 1 ∨ g = 3) :
    (2 * g) ∣ (6 * q) := by sorry
