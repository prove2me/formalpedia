-- Prove2me | Theorems.hex_90.hex_dc.Thm_TorusFiniteDiffCore_sumUpTo_zero
-- name    : TorusFiniteDiffCore.sumUpTo_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:33:51.655673+00:00
-- url     : https://prove2.me/theorems/90dcb5f8-01c1-5739-9b3b-da3cbdbc37df
-- title:
--   Sum Up To zero: Helper: sumUpTo of zero terms is zero
-- statement:
--   Helper: sumUpTo of zero terms is zero.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.sumUpTo_zero` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L85-L93

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.sumUpTo_zero (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → f j = 0) :
    sumUpTo n f = 0 := by sorry
