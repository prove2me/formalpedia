-- Prove2me | Theorems.hex_96.hex_7e.Thm_FrontierF133_chebV4_pair_odd
-- name    : FrontierF133.chebV4_pair_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:25:36.982858+00:00
-- url     : https://prove2.me/theorems/967e3de2-f6a5-53bb-950f-499fd9cf46ab
-- title:
--   Cheb V4 pair odd: 7. Parity invariance of chebV4: every v_m is odd (v_m % 2 = 1)
-- statement:
--   7. Parity invariance of chebV4: every v_m is odd (v_m % 2 = 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.chebV4_pair_odd` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L109-L116

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.chebV4_pair_odd (m : Nat) :
    chebV4 m % 2 = 1 ∧ chebV4 (m + 1) % 2 = 1 := by sorry
