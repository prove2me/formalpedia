-- Prove2me | Theorems.hex_81.hex_bb.Thm_FiniteFreeOttoVillani_jacobi_sharp_wall_curvature_nonneg
-- name    : FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:57:10.943994+00:00
-- url     : https://prove2.me/theorems/81bba950-593d-5e1b-9b17-c253a9da88e8
-- title:
--   Jacobi sharp wall curvature nonneg: (14) Corollary of (13): strict nonnegativity of the Jacobi wall curvature excess
-- statement:
--   (14) Corollary of (13): strict nonnegativity of the Jacobi wall curvature excess.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_nonneg` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L220-L226

theorem FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_nonneg (p q s c : Int) :
    ((p + q) * (p + q)) * ((s * s) * (c * c))
      ≤ (p * p * (c * c) + q * q * (s * s)) * (s * s + c * c) := by sorry
