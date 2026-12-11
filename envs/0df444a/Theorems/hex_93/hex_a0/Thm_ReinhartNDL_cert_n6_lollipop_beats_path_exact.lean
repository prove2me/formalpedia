-- Prove2me | Theorems.hex_93.hex_a0.Thm_ReinhartNDL_cert_n6_lollipop_beats_path_exact
-- name    : ReinhartNDL.cert_n6_lollipop_beats_path_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:35:45.497998+00:00
-- url     : https://prove2.me/theorems/93a01bac-d883-569d-a184-850c83186808
-- title:
--   Cert n6 lollipop beats path exact: Theorem 14: Exact zero-axiom kernel certificate for the rational separation
-- statement:
--   Theorem 14: Exact zero-axiom kernel certificate for the rational separation
--       between the P_6 upper bracket (197/125 = 1.576) and the KPK_{2,3,1} open bracket
--       (1578/1000, 1579/1000): 197 * 1000 < 125 * 1578 and 1578 < 1579.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.cert_n6_lollipop_beats_path_exact` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L546-L551

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.cert_n6_lollipop_beats_path_exact :
    (197 * 1000 < 125 * 1578) ∧ (1578 < 1579) := by sorry
