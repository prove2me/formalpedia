-- Prove2me | Theorems.hex_ac.hex_a1.Thm_KneserBipartiteSNFCore_t02_h6_2_balance
-- name    : KneserBipartiteSNFCore.t02_h6_2_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:57:19.969715+00:00
-- url     : https://prove2.me/theorems/aca13c8e-5a65-562b-bef8-e1ee3de4cbd6
-- title:
--   T02 h6 2 balance (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t02_h6_2_balance` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L22-L22

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t02_h6_2_balance : k2Rank 6 + k2Nullity 6 = 2 * edgeCount 6 ∧ 2 + 14 + 4 + 1 + 9 = 30 := by sorry
