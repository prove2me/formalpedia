-- Prove2me | Theorems.hex_55.hex_f7.Thm_FiniteFreeOttoVillani_circular_centered_curvature_4
-- name    : FiniteFreeOttoVillani.circular_centered_curvature_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:05.301421+00:00
-- url     : https://prove2.me/theorems/55f75516-a7df-5034-898c-b94d5e814935
-- title:
--   Circular centered curvature 4: (8) Centered circular unitary curvature lower bound (d = 4):
-- statement:
--   (8) Centered circular unitary curvature lower bound (d = 4):
--       when v1 + v2 + v3 + v4 = 0, sum_{i<j} (vi - vj)^2 = 4 (v1^2 + v2^2 + v3^2 + v4^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.circular_centered_curvature_4` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L119-L126

theorem FiniteFreeOttoVillani.circular_centered_curvature_4 (v1 v2 v3 v4 : Int) (hsum : v1 + v2 + v3 + v4 = 0) :
    (v1 - v2) * (v1 - v2) + (v1 - v3) * (v1 - v3) + (v1 - v4) * (v1 - v4)
      + (v2 - v3) * (v2 - v3) + (v2 - v4) * (v2 - v4) + (v3 - v4) * (v3 - v4)
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) := by sorry
