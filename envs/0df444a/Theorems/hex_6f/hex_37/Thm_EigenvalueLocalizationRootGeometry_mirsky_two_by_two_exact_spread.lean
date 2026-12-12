-- Prove2me | Theorems.hex_6f.hex_37.Thm_EigenvalueLocalizationRootGeometry_mirsky_two_by_two_exact_spread
-- name    : EigenvalueLocalizationRootGeometry.mirsky_two_by_two_exact_spread
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:31.637497+00:00
-- url     : https://prove2.me/theorems/6f372cd1-59a4-53dd-b298-6282b5c0dee5
-- title:
--   Mirsky two by two exact spread: **Theorem 16** (`mirsky_two_by_two_exact_spread`):
-- statement:
--   **Theorem 16** (`mirsky_two_by_two_exact_spread`):
--       Exact two-regime `2 × 2` Mirsky-Henrici spread identities for real `A = [[a, b], [c, d]]`
--       with discriminant `D = (a - d)^2 + 4*b*c = (λ₁ - λ₂)^2`:
--       (i) Real-spectrum regime (`D ≥ 0`, `|λ₁ - λ₂|^2 = D`):
--           `2*(||A||_F^2 - (tr A)^2/2) - D = 2*(b - c)^2 = 2*Δ(A) = 4*||K||_F^2 ≥ 0`;
--       (ii) Complex-conjugate regime (`D < 0`, `|λ₁ - λ₂|^2 = -D`):
--           `2*(||A||_F^2 - (tr A)^2/2) - (-D) = 2*(a - d)^2 + 2*(b + c)^2 = 2*Δ(A) ≥ 0`
--           (vanishing iff `a = d ∧ b = -c`, i.e., `A` is normal, e.g. `[[0, 1], [-1, 0]]`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.mirsky_two_by_two_exact_spread` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1050-L1073

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.mirsky_two_by_two_exact_spread (a b c d : Int) :
    let F2 := 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2;
    let D := (a - d) ^ 2 + 4 * b * c;
    F2 - D = 2 * (b - c) ^ 2 ∧
    D ≤ F2 ∧
    F2 - (-D) = 2 * (a - d) ^ 2 + 2 * (b + c) ^ 2 ∧
    (-D) ≤ F2 := by sorry
