-- Prove2me | Theorems.hex_6b.hex_64.Thm_Airr_8XVA1F_ym224_irrep_dim_power_dominance
-- name    : Airr_8XVA1F.ym224_irrep_dim_power_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:40:23.09154+00:00
-- url     : https://prove2.me/theorems/6b64bddd-2be4-539c-873f-3d0a6838c72e
-- title:
--   Ym224 irrep dim power dominance
-- statement:
--   Theorem 1: Universal dimension-power dominance d^2 <= d^m for all irrep dimensions d >= 1 and cage sizes m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8XVA1F.ym224_irrep_dim_power_dominance` from `src/lean/Core.lean` (`ARR-2026-2AEFVB7NTX8XVA1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) 't Hooft Magnetic-Vortex Free Energy, Electric-Magnetic Z_N Fourier Duality via Transfer-Matrix Positivity, Exact Tomboulis-Yaffe Confinement Tr", AIRR.SCIENCE record ARR-2026-2AEFVB7NTX8XVA1F, https://airr.science/papers/ARR-2026-2AEFVB7NTX8XVA1F/ â€” src/lean/Core.lean#L87-L90

theorem Airr_8XVA1F.ym224_irrep_dim_power_dominance (d m : Nat) (hd : 1 ≤ d) :
    d * d ≤ d ^ (m + 2) := by sorry
