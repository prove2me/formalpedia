-- Prove2me | Theorems.hex_53.hex_37.Thm_FrontierF132_odd_cycle_bezout_coprime
-- name    : FrontierF132.odd_cycle_bezout_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T00:56:11.902469+00:00
-- url     : https://prove2.me/theorems/53378103-214e-5e03-a364-f58ca006cf1f
-- title:
--   Odd cycle bezout coprime: 3. Coprimality Bezout certificate for ALL odd cycles C_{2m+1}:
-- statement:
--   3. Coprimality Bezout certificate for ALL odd cycles C_{2m+1}:
--       m(m+1) * (-2) + (2m+1) * (m + 1) ... Wait: check explicit Bezout identity!
--       Look: 4 * (m * (m + 1)) + (-2 * m - 1) * (2 * m + 1) = -1, equivalently
--       (2*m + 1) * (2*m + 1) - 4 * (m * (m + 1)) = 1 for ALL integers m!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF132.odd_cycle_bezout_coprime` from `src/lean/CycleTorusDistanceSNFCore.lean` (`ARR-2026-1QX6JK9YYX952ACV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Unimodular Reduction and Exact Integral Smith Normal Forms of Distance Matrices on Arbitrary Cycle Tori and Unified Tree-Cycle-Hamming Products", AIRR.SCIENCE record ARR-2026-1QX6JK9YYX952ACV, https://airr.science/papers/ARR-2026-1QX6JK9YYX952ACV/ â€” src/lean/CycleTorusDistanceSNFCore.lean#L25-L43

theorem FrontierF132.odd_cycle_bezout_coprime (m : Int) :
    (2 * m + 1) * (2 * m + 1) - 4 * (m * (m + 1)) = 1 := by sorry
