-- Prove2me | Theorems.hex_8f.hex_83.Thm_Airr_84YTFB_thm21_casimir_and_telescoping_core
-- name    : Airr_84YTFB.thm21_casimir_and_telescoping_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:04:40.808814+00:00
-- url     : https://prove2.me/theorems/8f835a6b-3f61-52cd-bc59-b2e6e043c5f3
-- title:
--   Thm21 casimir and telescoping core
-- statement:
--   Theorem 2.1 algebraic core: (1) Second-lowest exterior Casimir strictly dominates fundamental Casimir for all N = k + 4 >= 4: (k + 4)^2 < 2 * (k + 2) * (k + 5) + 1  (i.e. N * C2(Lambda^2) > N * C2(F) = N^2 - 1). (2) Exact degree-2 finite telescoping count on 7 background staples: sum_{k=2}^7 (k-1) = 21. (3) Exact inverse-Cartan entry positivity: (r + 1) * (d + 1) >= 1 for all r, d : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_84YTFB.thm21_casimir_and_telescoping_core` from `src/lean/Core.lean` (`ARR-2026-7345H2XSQT84YTFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Uniform All-Rank (SU(N) for Every N >= 2) Infinite-Volume Mass Gap and Gibbs Uniqueness for Four-Dimensional D4 Heat-Kernel Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-7345H2XSQT84YTFB, https://airr.science/papers/ARR-2026-7345H2XSQT84YTFB/ — src/lean/Core.lean#L31-L39

theorem Airr_84YTFB.thm21_casimir_and_telescoping_core :
    (∀ k : Nat, (k + 4) * (k + 4) < 2 * (k + 2) * (k + 5) + 1) ∧
    (1 + 2 + 3 + 4 + 5 + 6 = 21) ∧
    (∀ r d : Nat, 1 ≤ (r + 1) * (d + 1)) := by sorry
