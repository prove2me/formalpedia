-- Prove2me | Theorems.hex_51.hex_46.Thm_FrontierF133_pellLucasH_always_odd
-- name    : FrontierF133.pellLucasH_always_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:58.755301+00:00
-- url     : https://prove2.me/theorems/5146c5e6-0fc8-5acf-b258-9b306febf761
-- title:
--   Pell Lucas H always odd (ARR-2026-5AHR0YSZ4A8X88DZ)
-- statement:
--   Formalized theorem `FrontierF133.pellLucasH_always_odd` from **Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, and Pell-Lucas Collapse** (`ARR-2026-5AHR0YSZ4A8X88DZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L169-L170

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.pellLucasH_always_odd (m : Nat) : pellLucasH m % 2 = 1 := by sorry
