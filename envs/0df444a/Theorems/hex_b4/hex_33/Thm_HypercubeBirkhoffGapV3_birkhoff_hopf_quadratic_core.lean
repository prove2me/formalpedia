-- Prove2me | Theorems.hex_b4.hex_33.Thm_HypercubeBirkhoffGapV3_birkhoff_hopf_quadratic_core
-- name    : HypercubeBirkhoffGapV3.birkhoff_hopf_quadratic_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:17.84601+00:00
-- url     : https://prove2.me/theorems/b433c9be-f242-5780-ac18-dc2fbbcbec22
-- title:
--   Birkhoff hopf quadratic core: Theorem 1a (Exact Birkhoff-Hopf Quadratic Identity & Sharp Contraction Core — Non-Strict and Strict):
-- statement:
--   Theorem 1a (Exact Birkhoff-Hopf Quadratic Identity & Sharp Contraction Core — Non-Strict and Strict):
--       For any rational `κ = kn/kd >= 1` (`0 < kd <= kn`), total mass `R > 0`, and `0 <= y <= x <= R`:
--       1. Exact identity:
--          `4*(kn^2*(R - x)*y - kd^2*x*(R - y)) = kn^2*(R - (x - y))^2 - kd^2*(R + (x - y))^2 - (kn^2 - kd^2)*(x + y - R)^2`.
--       2. If `kd^2 * x * (R - y) <= kn^2 * (R - x) * y`, then `(kn + kd) * (x - y) <= (kn - kd) * R`.
--       3. If `kd^2 * x * (R - y) <  kn^2 * (R - x) * y`, then `(kn + kd) * (x - y) <  (kn - kd) * R`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.birkhoff_hopf_quadratic_core` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L127-L186

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.birkhoff_hopf_quadratic_core
    (kn kd R x y : Int)
    (hkd : 0 < kd) (hk : kd ≤ kn) (hR : 0 < R) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxR : x ≤ R) :
    let d := x - y
    let s := x + y - R
    4 * (kn * kn * (R - x) * y - kd * kd * x * (R - y)) =
      (kn * (R - d)) * (kn * (R - d)) - (kd * (R + d)) * (kd * (R + d)) -
      (kn * kn - kd * kd) * (s * s) ∧
    (kd * kd * x * (R - y) ≤ kn * kn * (R - x) * y → (kn + kd) * d ≤ (kn - kd) * R) ∧
    (kd * kd * x * (R - y) < kn * kn * (R - x) * y → (kn + kd) * d < (kn - kd) * R) := by sorry
