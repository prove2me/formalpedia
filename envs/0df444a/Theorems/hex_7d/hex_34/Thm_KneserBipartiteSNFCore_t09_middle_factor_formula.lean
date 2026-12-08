-- Prove2me | Theorems.hex_7d.hex_34.Thm_KneserBipartiteSNFCore_t09_middle_factor_formula
-- name    : KneserBipartiteSNFCore.t09_middle_factor_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:01:18.00661+00:00
-- url     : https://prove2.me/theorems/7d347d2d-19f4-505d-b9c1-4bedec577f7d
-- title:
--   T09 middle factor formula (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t09_middle_factor_formula` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L42-L43

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t09_middle_factor_formula (n : Nat) (hn : n >= 6) :
    2 * n - 8 = 2 * (n - 4) := by sorry
