-- Prove2me | Theorems.hex_5c.hex_8a.Thm_FrontierF133_mobius_adj_mod6_split
-- name    : FrontierF133.mobius_adj_mod6_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:00.328379+00:00
-- url     : https://prove2.me/theorems/5c8a153f-7451-5f66-80fb-d5372e993027
-- title:
--   Mobius adj mod6 split: 11. Mobius adjacency mod-6 period split
-- statement:
--   11. Mobius adjacency mod-6 period split.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.mobius_adj_mod6_split` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L146-L148

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.mobius_adj_mod6_split (n : Nat) (h3 : 3 ∣ n) :
    (n % 2 = 1 → n % 6 = 3) ∧ (n % 2 = 0 → n % 6 = 0) := by sorry
