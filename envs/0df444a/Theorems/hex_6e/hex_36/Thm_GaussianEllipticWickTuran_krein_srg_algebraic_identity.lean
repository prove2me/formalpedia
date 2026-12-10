-- Prove2me | Theorems.hex_6e.hex_36.Thm_GaussianEllipticWickTuran_krein_srg_algebraic_identity
-- name    : GaussianEllipticWickTuran.krein_srg_algebraic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:58:13.733236+00:00
-- url     : https://prove2.me/theorems/6e36f69a-7c13-523f-a609-cf2d5894c2fc
-- title:
--   Krein srg algebraic identity: Exact triangle-free Krein inequality on SRGs (n, d, 0, mu) with r > 0 > s:
-- statement:
--   Exact triangle-free Krein inequality on SRGs (n, d, 0, mu) with r > 0 > s:
--       For d = r*|s| + |s| - r, (|s| - 1)*(2*r*|s| + |s| - d) <= (d - |s|)*(r + 1)^2
--       reduces identically to r*(|s| - 1)*(|s| + 1) <= r*(|s| - 1)*(r + 1)^2, i.e., |s| <= r^2 + 2r!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.krein_srg_algebraic_identity` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L357-L371

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.krein_srg_algebraic_identity (r s_abs : Int) :
    let d : Int := r * s_abs + s_abs - r
    (s_abs - 1) * (2 * r * s_abs + s_abs - d) = r * ((s_abs - 1) * (s_abs + 1)) ∧
    (d - s_abs) * (r + 1) ^ 2 = r * ((s_abs - 1) * (r + 1) ^ 2) := by sorry
