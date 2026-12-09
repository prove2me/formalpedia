-- Prove2me | Theorems.hex_60.hex_f6.Thm_TorusFiniteDiffCore_fwdDiff_succ_inner
-- name    : TorusFiniteDiffCore.fwdDiff_succ_inner
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:33:40.465943+00:00
-- url     : https://prove2.me/theorems/60f63b4f-3328-5774-b272-83cc1e9456c0
-- title:
--   Fwd Diff succ inner: Helper: Delta^(k+1) f x = Delta^k (fun t => f (t + 1) - f t) x
-- statement:
--   Helper: Delta^(k+1) f x = Delta^k (fun t => f (t + 1) - f t) x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.fwdDiff_succ_inner` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L45-L52

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.fwdDiff_succ_inner (k : Nat) (f : Int → Int) (x : Int) :
    fwdDiff (k + 1) f x = fwdDiff k (fun t => f (t + 1) - f t) x := by sorry
