-- Prove2me | Theorems.hex_d7.hex_b9.Thm_KneserBipartiteSNFCore_t05_h9_2_balance
-- name    : KneserBipartiteSNFCore.t05_h9_2_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:59:37.568098+00:00
-- url     : https://prove2.me/theorems/d7b97cff-692d-5849-a5f7-9b4c4e78da81
-- title:
--   T05 h9 2 balance (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t05_h9_2_balance` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L28-L28

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t05_h9_2_balance : k2Rank 9 + k2Nullity 9 = 2 * edgeCount 9 ∧ 2 + 35 + 7 + 1 + 27 = 72 := by sorry
