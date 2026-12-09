-- Prove2me | Theorems.hex_53.hex_4d.Thm_FrontierF133_mobius_even_dist_factor_ge3
-- name    : FrontierF133.mobius_even_dist_factor_ge3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:25:51.766223+00:00
-- url     : https://prove2.me/theorems/534d6625-3284-5d5c-b036-753787e081b7
-- title:
--   Mobius even dist factor ge3: 10. Mobius even-distance factor bound: 2*m^2 + 2*m - 1 >= 3 for m >= 1
-- statement:
--   10. Mobius even-distance factor bound: 2*m^2 + 2*m - 1 >= 3 for m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.mobius_even_dist_factor_ge3` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L139-L143

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.mobius_even_dist_factor_ge3 (m : Nat) (hm : 1 ≤ m) :
    3 ≤ 2 * m * m + 2 * m - 1 := by sorry
