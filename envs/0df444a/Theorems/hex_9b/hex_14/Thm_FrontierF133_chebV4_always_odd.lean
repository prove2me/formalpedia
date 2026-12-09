-- Prove2me | Theorems.hex_9b.hex_14.Thm_FrontierF133_chebV4_always_odd
-- name    : FrontierF133.chebV4_always_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:47.45281+00:00
-- url     : https://prove2.me/theorems/9b141f28-821f-5043-84e5-d1ef8aae6d67
-- title:
--   Cheb V4 always odd (ARR-2026-5AHR0YSZ4A8X88DZ)
-- statement:
--   Formalized theorem `FrontierF133.chebV4_always_odd` from **Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, and Pell-Lucas Collapse** (`ARR-2026-5AHR0YSZ4A8X88DZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L118-L119

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.chebV4_always_odd (m : Nat) : chebV4 m % 2 = 1 := by sorry
