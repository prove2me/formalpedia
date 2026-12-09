-- Prove2me | Theorems.hex_7d.hex_5f.Thm_TorusFiniteDiffCore_ipow_shift_sub
-- name    : TorusFiniteDiffCore.ipow_shift_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:33:59.979433+00:00
-- url     : https://prove2.me/theorems/7d5feee2-a440-58c1-9015-76c295e19337
-- title:
--   Ipow shift sub: Exact (x+1)^d - x^d polynomial expansion (degree strictly drops by 1)
-- statement:
--   Exact (x+1)^d - x^d polynomial expansion (degree strictly drops by 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.ipow_shift_sub` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L95-L191

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.ipow_shift_sub (d : Nat) :
    ∃ (coeffs : Nat → Int), ∀ t : Int,
      ipow (t + 1) d - ipow t d = sumUpTo d (fun j => coeffs j * ipow t j) := by sorry
