-- Prove2me | Theorems.hex_56.hex_4d.Thm_GromovDistanceSNFCore_even_cycle_antipodal_cancel
-- name    : GromovDistanceSNFCore.even_cycle_antipodal_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:18.215257+00:00
-- url     : https://prove2.me/theorems/564df6ce-095b-584b-8e1a-664ad40ec2a3
-- title:
--   Even cycle antipodal cancel: 3. Even-cycle antipodal Gromov null-row identity:
-- statement:
--   3. Even-cycle antipodal Gromov null-row identity:
--       if d(x, i) + d(x, k+i) = k and d(x, 0) + d(x, k) = k, and d0i + d0ki = k,
--       then Gromov(i, x) + Gromov(k+i, x) - Gromov(k, x) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.even_cycle_antipodal_cancel` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L28-L34

theorem GromovDistanceSNFCore.even_cycle_antipodal_cancel (dxi dxki dx0 dxk d0i d0ki k : Int)
    (h1 : dxi + dxki = k) (h2 : dx0 + dxk = k) (h3 : d0i + d0ki = k) :
    (dxi - d0i - dx0) + (dxki - d0ki - dx0) - (dxk - k - dx0) = 0 := by sorry
