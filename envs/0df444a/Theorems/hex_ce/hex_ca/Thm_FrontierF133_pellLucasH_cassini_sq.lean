-- Prove2me | Theorems.hex_ce.hex_ca.Thm_FrontierF133_pellLucasH_cassini_sq
-- name    : FrontierF133.pellLucasH_cassini_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:53.308404+00:00
-- url     : https://prove2.me/theorems/cecaacbd-3112-5366-a740-0556daa240da
-- title:
--   Pell Lucas H cassini sq: 8. Pell-Lucas Cassini identity: (H_{k+1}^2 - 2*H_{k+1}*H_k - H_k^2)^2 = 4
-- statement:
--   8. Pell-Lucas Cassini identity: (H_{k+1}^2 - 2*H_{k+1}*H_k - H_k^2)^2 = 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.pellLucasH_cassini_sq` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L122-L130

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.pellLucasH_cassini_sq (k : Nat) :
    (pellLucasH (k + 1) * pellLucasH (k + 1) - 2 * pellLucasH (k + 1) * pellLucasH k - pellLucasH k * pellLucasH k) *
      (pellLucasH (k + 1) * pellLucasH (k + 1) - 2 * pellLucasH (k + 1) * pellLucasH k - pellLucasH k * pellLucasH k) = 4 := by sorry
