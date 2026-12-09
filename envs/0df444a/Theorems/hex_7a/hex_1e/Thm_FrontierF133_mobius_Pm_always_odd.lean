-- Prove2me | Theorems.hex_7a.hex_1e.Thm_FrontierF133_mobius_Pm_always_odd
-- name    : FrontierF133.mobius_Pm_always_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:23.76485+00:00
-- url     : https://prove2.me/theorems/7a1ec1a0-367a-5615-b8ba-cb600a6dfffb
-- title:
--   Mobius Pm always odd: 15. Even Mobius Perron factor P_m = 2*m^2 + 2*m - 1 (valid for m >= 1) is always odd
-- statement:
--   15. Even Mobius Perron factor P_m = 2*m^2 + 2*m - 1 (valid for m >= 1) is always odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.mobius_Pm_always_odd` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L173-L176

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.mobius_Pm_always_odd (m : Nat) (hm : 1 ≤ m) :
    (2 * (m * m) + 2 * m - 1) % 2 = 1 := by sorry
