-- Prove2me | Theorems.hex_db.hex_55.Thm_KneserBipartiteSNFCore_t01_edge_cycle_split
-- name    : KneserBipartiteSNFCore.t01_edge_cycle_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:55:56.447777+00:00
-- url     : https://prove2.me/theorems/db552cde-483c-597d-9dfd-605c06926c11
-- title:
--   T01 edge cycle split (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t01_edge_cycle_split` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L10-L20

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t01_edge_cycle_split (n : Nat) (hn : n >= 6) :
    edgeCount n = n + k2Nullity n := by sorry
