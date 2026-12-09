-- Prove2me | Theorems.hex_d8.hex_77.Thm_FrontierF133_chebT2_cassini
-- name    : FrontierF133.chebT2_cassini
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:35.329837+00:00
-- url     : https://prove2.me/theorems/d8779c9c-77e9-5c1b-9282-c18d03939fba
-- title:
--   Cheb T2 cassini: 5. Chebyshev T_m(2) Cassini invariant: T_{k+1}^2 - 4*T_{k+1}*T_k + T_k^2 = -3
-- statement:
--   5. Chebyshev T_m(2) Cassini invariant: T_{k+1}^2 - 4*T_{k+1}*T_k + T_k^2 = -3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.chebT2_cassini` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L89-L96

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.chebT2_cassini (k : Nat) :
    chebT2 (k + 1) * chebT2 (k + 1) - 4 * chebT2 (k + 1) * chebT2 k + chebT2 k * chebT2 k = -3 := by sorry
