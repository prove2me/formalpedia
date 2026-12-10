-- Prove2me | Theorems.hex_67.hex_7a.Thm_FiniteFreeOttoVillani_strong_convexity_hwi_reduction
-- name    : FiniteFreeOttoVillani.strong_convexity_hwi_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:54:46.958322+00:00
-- url     : https://prove2.me/theorems/677a23a9-bb7a-509f-9e98-76d81fb31cec
-- title:
--   Strong convexity hwi reduction: (4) Exact HWI inequality reduction: from 2 * dF <= 2 * <g, w> - kappa * ||w||^2 and
-- statement:
--   (4) Exact HWI inequality reduction: from 2 * dF <= 2 * <g, w> - kappa * ||w||^2 and
--       Cauchy-Schwarz <g, w> <= G * W, deduce 2 * dF <= 2 * G * W - kappa * W^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.strong_convexity_hwi_reduction` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L71-L77

theorem FiniteFreeOttoVillani.strong_convexity_hwi_reduction (kappa dF ip G W : Int)
    (hconv : 2 * dF ≤ 2 * ip - kappa * (W * W))
    (hcs : ip ≤ G * W) :
    2 * dF ≤ 2 * (G * W) - kappa * (W * W) := by sorry
