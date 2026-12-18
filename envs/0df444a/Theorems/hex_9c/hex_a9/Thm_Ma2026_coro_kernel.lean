-- Prove2me | Theorems.hex_9c.hex_a9.Thm_Ma2026_coro_kernel
-- name    : Ma2026.coro_kernel
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:59:00.352587+00:00
-- url     : https://prove2.me/theorems/9ca96564-5aae-5a12-afef-c7ec681d8b6e
-- title:
--   Corollary 1 (kernel part): a minimally PPT covariance matrix has dim ker(V + i Omega) = dim ker(V + i OmegaTilde) = m - r with r even
-- statement:
--   For mA, mB >= 1 and a minimally PPT covariance matrix V (PPT, and no PPT covariance matrix lies strictly below it), the complex kernels of V + i Omega and V + i OmegaTilde have the same dimension, that dimension is at most m = mA + mB, and m minus it is even.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Corollary 1 (c:rank), kernel statement

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem coro_kernel (mA mB : ℕ) (hmA : 1 ≤ mA) (hmB : 1 ≤ mB)
    (V : Matrix (Idx mA mB) (Idx mA mB) ℝ) (hV : IsMinPPT mA mB V) :
    Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaTilde mA mB)).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin) ≤ mA + mB ∧
    Even (mA + mB -
      Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin)) := by
  sorry

end Ma2026
