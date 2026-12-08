-- Prove2me | Theorems.hex_b8.hex_87.Thm_KneserBipartiteSNFCore_t07_perron_diff_vanishes_at_8
-- name    : KneserBipartiteSNFCore.t07_perron_diff_vanishes_at_8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:00:36.177903+00:00
-- url     : https://prove2.me/theorems/b887478c-a2a2-53c7-8005-8aa16bf56986
-- title:
--   T07 perron diff vanishes at 8 (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t07_perron_diff_vanishes_at_8` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L32-L33

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t07_perron_diff_vanishes_at_8 :
    ((8 - 1) * (8 - 8) : Int) / 2 = 0 := by sorry
