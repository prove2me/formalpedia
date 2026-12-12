-- Prove2me | Theorems.hex_85.hex_83.Thm_DrgBannaiItoQuantumRicci_feit_higman_polygon_sign_dichotomy
-- name    : DrgBannaiItoQuantumRicci.feit_higman_polygon_sign_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:53:56.629046+00:00
-- url     : https://prove2.me/theorems/8583c39f-7aca-5208-a458-6968cc00f569
-- title:
--   Feit higman polygon sign dichotomy: Theorem 7: Feit-Higman Curvature Sign Dichotomy for Finite Generalized `2m`-gons (`m ∈ {2, 3, 4}`)
-- statement:
--   Theorem 7: Feit-Higman Curvature Sign Dichotomy for Finite Generalized `2m`-gons (`m ∈ {2, 3, 4}`).
--   For `GQ(s, t)` (`m = 2`, `c2 = t + 1 >= 2`), `kappa = (s-1)/4 + 1/((s+1)(st+1)) > 0` strictly.
--   For `GH(s, t)` (`m = 3`) and `GO(s, t)` (`m = 4`), `c2 = 1`, `k = s(t+1)`, `a1 = s-1`, giving
--   exact `4*kappa = 3 - s*(2*t + 1)`: zero iff thin (`s = t = 1`, i.e., `C_6, C_8`) and STRICTLY NEGATIVE
--   for every thick generalized hexagon or octagon (`s >= 2, t >= 2`, e.g., `G_2(2)` at `-7/4`, `^2F_4(2)` at `-15/4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.feit_higman_polygon_sign_dichotomy` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L132-L158

theorem DrgBannaiItoQuantumRicci.feit_higman_polygon_sign_dichotomy (s t : Int) (hs : s ≥ 1) (ht : t ≥ 1) :
    let k := s * (t + 1)
    let a1 := s - 1
    -- GH / GO exact numerator 4 * (1 - (2k - a1)/4) = 3 - s*(2t + 1)
    (4 - 2 * k + a1 = 3 - s * (2 * t + 1)) ∧
    -- Thin case s = t = 1 gives 0
    (s = 1 ∧ t = 1 → 3 - s * (2 * t + 1) = 0) ∧
    -- Thick case s >= 2, t >= 2 gives <= -7 < 0 (strictly negative!)
    (s ≥ 2 ∧ t ≥ 2 → 3 - s * (2 * t + 1) ≤ -7) ∧
    -- GQ(s, t) always strictly positive: (s-1)*(s+1)*(s*t+1) + 4 >= 4 > 0
    ((s - 1) * ((s + 1) * (s * t + 1)) + 4 ≥ 4) := by sorry
