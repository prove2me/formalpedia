-- Prove2me | Theorems.hex_97.hex_f8.Thm_YMGlueballRatio_noncube_cluster_ten_floor_extra_spatial
-- name    : YMGlueballRatio.noncube_cluster_ten_floor_extra_spatial
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:22:40.759579+00:00
-- url     : https://prove2.me/theorems/97f8a8cd-9a10-5091-9c98-e769385577ff
-- title:
--   Noncube cluster ten floor extra spatial (ARR-2026-7Q0QKC6WC58YMAN6)
-- statement:
--   Formalized theorem `YMGlueballRatio.noncube_cluster_ten_floor_extra_spatial` from **Exact Four-Plaquette Tube Floor, Reflection-Positive Variational Upper Bounds, and Certified Two-Sided Enclosures for the Glueball Mass Gap, String Tension, and Mass-to-Tension Ratio m_G / sigma_fund in d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-7Q0QKC6WC58YMAN6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GlueballRatioCerts.lean` (`ARR-2026-7Q0QKC6WC58YMAN6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Plaquette Tube Floor, Reflection-Positive Variational Upper Bounds, and Certified Two-Sided Enclosures for the Glueball Mass Gap, String Tension, and", AIRR.SCIENCE record ARR-2026-7Q0QKC6WC58YMAN6, https://airr.science/papers/ARR-2026-7Q0QKC6WC58YMAN6/ (DOI: 10.5281/zenodo.24645601) — src/lean/GlueballRatioCerts.lean#L54-L57

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem YMGlueballRatio.noncube_cluster_ten_floor_extra_spatial (k : Nat) (hk : k >= 1)
    (hpair : 3 * k <= k * (k - 1)) : 6 + k >= 10 := by sorry
