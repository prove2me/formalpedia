-- Prove2me | Theorems.hex_d3.hex_30.Thm_EigenvalueLocalizationRootGeometry_newton_maclaurin_quartic_k2_15sq_sos
-- name    : EigenvalueLocalizationRootGeometry.newton_maclaurin_quartic_k2_15sq_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:03:04.433895+00:00
-- url     : https://prove2.me/theorems/d330b11f-c0f1-5723-86b5-8776c1233649
-- title:
--   Newton maclaurin quartic k2 15sq sos: **Theorem 26** (`newton_maclaurin_quartic_k2_15sq_sos`):
-- statement:
--   **Theorem 26** (`newton_maclaurin_quartic_k2_15sq_sos`):
--       Exact quartic (`N = 4`) interior Newton-Maclaurin `k = 2` 15-square SOS identity and
--       dual `k = 3` 6-square SOS identity for ALL real roots `r₁, r₂, r₃, r₄ : Int`
--       (positive, zero, or negative!):
--       (i) `288*(E₂^2 - E₁*E₃) = 8*e₂^2 - 18*e₁*e₃
--            = ∑_{4 triples} tripleNewtonSOS + 4*((r₁r₂ - r₃r₄)^2 + (r₁r₃ - r₂r₄)^2 + (r₁r₄ - r₂r₃)^2) ≥ 0`;
--       (ii) `48*(E₃^2 - E₂*E₄) = 3*e₃^2 - 8*e₂*e₄ = ∑_{6 pairs} (r_k*r_l*(r_i - r_j))^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.newton_maclaurin_quartic_k2_15sq_sos` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1638-L1684

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.newton_maclaurin_quartic_k2_15sq_sos (r₁ r₂ r₃ r₄ : Int) :
    let e₁ := r₁ + r₂ + r₃ + r₄;
    let e₂ := r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄;
    let e₃ := r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄;
    let e₄ := r₁ * r₂ * r₃ * r₄;
    8 * e₂ ^ 2 - 18 * e₁ * e₃
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) ∧
    18 * e₁ * e₃ ≤ 8 * e₂ ^ 2 ∧
    3 * e₃ ^ 2 - 8 * e₂ * e₄
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 ∧
    8 * e₂ * e₄ ≤ 3 * e₃ ^ 2 := by sorry
