-- Prove2me | Theorems.hex_4f.hex_53.Thm_KneserBipartiteSNFCore_t08_perron_diff_nonzero
-- name    : KneserBipartiteSNFCore.t08_perron_diff_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:00:55.034015+00:00
-- url     : https://prove2.me/theorems/4f53dd28-ecfd-5c33-a41d-dfe0f3672885
-- title:
--   T08 perron diff nonzero (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t08_perron_diff_nonzero` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L35-L40

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t08_perron_diff_nonzero (n : Int) (hn1 : n ≠ 1) (hn8 : n ≠ 8) :
    (n - 1) * (n - 8) ≠ 0 := by sorry
