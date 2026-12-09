-- Prove2me | Theorems.hex_cb.hex_7a.Thm_YM180_real_part_suN_projection_bound
-- name    : YM180.real_part_suN_projection_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:38:11.913994+00:00
-- url     : https://prove2.me/theorems/cb7a1181-0c4a-530d-9af7-55fbad93ae31
-- title:
--   Real part su N projection bound
-- statement:
--   ============================================================================ Theorem 2: Exact All-SU(N) Real-Part Projection Inequality (Theorem 2.2) 1/2 * (1 + ((N-2)/N) * (rn/rd)) <= (N-1)/N  <=>  N*rd + (N-2)*rn <= 2*(N-1)*rd ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM180.real_part_suN_projection_bound` from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L139-L155

theorem YM180.real_part_suN_projection_bound (N rn rd : Nat) (hN : 2 ≤ N) (hr : rn ≤ rd) :
    N * rd + (N - 2) * rn ≤ 2 * (N - 1) * rd := by sorry
