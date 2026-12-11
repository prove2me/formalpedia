-- Prove2me | Theorems.hex_54.hex_f8.Thm_FiniteFreeAnticommutator_d4_O4_vs_U4_nonproportional_splitting
-- name    : FiniteFreeAnticommutator.d4_O4_vs_U4_nonproportional_splitting
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:37.403699+00:00
-- url     : https://prove2.me/theorems/54f84dfc-0211-5358-b673-f911e7acc996
-- title:
--   D4 O4 vs U4 nonproportional splitting: Theorem 5.1(c): Exact `O(4)` vs `U(4)` non-proportional splitting on `(P_2, P_2)`:
-- statement:
--   Theorem 5.1(c): Exact `O(4)` vs `U(4)` non-proportional splitting on `(P_2, P_2)`:
--       `5/6` defect ratio at `k = 2, 3`, vs `2/3 ≠ 5/6` at `k = 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d4_O4_vs_U4_nonproportional_splitting` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L361-L368

theorem FiniteFreeAnticommutator.d4_O4_vs_U4_nonproportional_splitting :
    6 * (-10 : Int) = 5 * (-12) ∧
    6 * (10 : Int) = 5 * 12 ∧
    3 * (2 : Int) = 2 * 3 ∧
    6 * (2 : Int) ≠ 5 * 3 := by sorry
