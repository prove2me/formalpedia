-- Prove2me | Theorems.hex_6f.hex_63.Thm_DrgBannaiItoQuantumRicci_taylor_graphs_universal_all_c2_ge_2
-- name    : DrgBannaiItoQuantumRicci.taylor_graphs_universal_all_c2_ge_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:03:29.855068+00:00
-- url     : https://prove2.me/theorems/6f639570-cf7a-5322-acbc-d4e6bf1ebf31
-- title:
--   Taylor graphs universal all c2 ge 2: Theorem 18: UNIVERSAL Parabola Saturation for EVERY Taylor Graph with `c2 >= 2`
-- statement:
--   Theorem 18: UNIVERSAL Parabola Saturation for EVERY Taylor Graph with `c2 >= 2`
--   (i.e. all `D = 3` antipodal `2`-covers of `K_{k+1}` excluding `C_6` at `c2 = 1`),
--   plus the folded boundary instances `J̄(8, 4)` (`(35, 16, 6, 8)`) and `((1/2)Q_8)̄` (`(64, 28, 12, 12)`).
--   By BCN Theorem 1.5.3, every Taylor graph with `c2 >= 2` has `v = 2*(k + 1)`, `a1 = k - 1 - c2`,
--   and `c2 + 1 <= k <= 3*c2 - 1`. Concavity in `k` yields:
--     `2*k*c2 - 4*k + 4*c2 - a1^2 = (k - (c2 + 1))*(3*c2 - 1 - k) + 2*(c2^2 + 2*c2 - k - 1) >= 2*c2*(c2 - 1) >= 4`,
--   so multiplying by `v = 2*(k + 1) >= 8` strictly exceeds `4*c2` for EVERY Taylor graph with `c2 >= 2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.taylor_graphs_universal_all_c2_ge_2` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L540-L571

theorem DrgBannaiItoQuantumRicci.taylor_graphs_universal_all_c2_ge_2 (c2 k : Int)
    (hc2 : c2 ≥ 2) (hkl : k ≥ c2 + 1) (hku : k ≤ 3 * c2 - 1) :
    let v := 2 * (k + 1)
    let a1 := k - 1 - c2
    (2 * k * c2 - 4 * k + 4 * c2 - a1 * a1) * v > 4 * c2 ∧
    -- Concrete folded m = 4 boundary instances: J̄(8,4) (35,16,6,8) and ((1/2)Q_8)̄ (64,28,12,12)
    ((2 * (16 : Int) * 8 - 4 * 16 + 4 * 8 - 6 * 6) * 35 > 4 * 8) ∧
    ((2 * (28 : Int) * 12 - 4 * 28 + 4 * 12 - 12 * 12) * 64 > 4 * 12) := by sorry
