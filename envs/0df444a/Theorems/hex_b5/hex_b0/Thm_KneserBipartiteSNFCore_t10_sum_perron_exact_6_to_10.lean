-- Prove2me | Theorems.hex_b5.hex_b0.Thm_KneserBipartiteSNFCore_t10_sum_perron_exact_6_to_10
-- name    : KneserBipartiteSNFCore.t10_sum_perron_exact_6_to_10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:01:45.300297+00:00
-- url     : https://prove2.me/theorems/b5b01b30-a0b6-5369-91b0-d73099f29b30
-- title:
--   T10 sum perron exact 6 to 10 (ARR-2026-6NDWC2EK3A9BJAGB)
-- statement:
--   Formalized theorem `KneserBipartiteSNFCore.t10_sum_perron_exact_6_to_10` from **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/KneserBipartiteSNFCore.lean` (`ARR-2026-6NDWC2EK3A9BJAGB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean#L45-L50

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem KneserBipartiteSNFCore.t10_sum_perron_exact_6_to_10 :
    (3 * 36 + 30 - 16) / 2 = 61 ∧
    (3 * 49 + 35 - 16) / 2 = 83 ∧
    (3 * 64 + 40 - 16) / 2 = 108 ∧
    (3 * 81 + 45 - 16) / 2 = 136 ∧
    (3 * 100 + 50 - 16) / 2 = 167 := by sorry
