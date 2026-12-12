-- Prove2me | Theorems.hex_91.hex_d1.Thm_DrgBannaiItoQuantumRicci_drg_parabola_lower_bound
-- name    : DrgBannaiItoQuantumRicci.drg_parabola_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:53:17.075353+00:00
-- url     : https://prove2.me/theorems/91d1fa88-b86c-5822-84d5-8f51484bb0b2
-- title:
--   Drg parabola lower bound: Theorem 3: Exact completing-the-square identity and universal `N(w)`-independent parabola lower bound
-- statement:
--   Theorem 3: Exact completing-the-square identity and universal `N(w)`-independent parabola lower bound
--   for arbitrary-diameter DRGs: `4*c2*f(x) = (2x - a1)^2 + (2k*c2 + a1*c2 - 4k + 4*c2 - a1^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.drg_parabola_lower_bound` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L75-L83

theorem DrgBannaiItoQuantumRicci.drg_parabola_lower_bound (k a1 c2 x : Int) :
    4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
      = (2 * x - a1) * (2 * x - a1) + (2 * k * c2 + a1 * c2 - 4 * k + 4 * c2 - a1 * a1) ∧
    (2 * x - a1) * (2 * x - a1) ≥ 0 := by sorry
