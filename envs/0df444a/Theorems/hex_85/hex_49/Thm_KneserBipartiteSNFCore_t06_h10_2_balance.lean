-- Prove2me | Theorems.hex_85.hex_49.Thm_KneserBipartiteSNFCore_t06_h10_2_balance
-- name    : KneserBipartiteSNFCore.t06_h10_2_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:00:07.750662+00:00
-- url     : https://prove2.me/theorems/854996c7-ddf7-5b30-8287-9490abe751c0
-- title:
--   T06 h10 2 balance (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t06_h10_2_balance` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L30-L30

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t06_h10_2_balance : k2Rank 10 + k2Nullity 10 = 2 * edgeCount 10 ∧ 2 + 44 + 8 + 1 + 35 = 90 := by sorry
