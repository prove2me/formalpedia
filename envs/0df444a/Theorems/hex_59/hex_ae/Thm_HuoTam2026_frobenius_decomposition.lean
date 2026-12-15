-- Prove2me | Theorems.hex_59.hex_ae.Thm_HuoTam2026_frobenius_decomposition
-- name    : HuoTam2026.frobenius_decomposition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T17:16:55.655998+00:00
-- url     : https://prove2.me/theorems/59ae35ff-064b-5842-b590-8f02314851cb
-- title:
--   sum w_i ||Z_i - A||_F^2 = tr V + ||W - A||_F^2
-- statement:
--   For every matrix A, the weighted squared Frobenius distance of the inputs to A is tr V + ||W - A||_F^2.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Proof of Theorem 4.1

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem frobenius_decomposition {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) (A : Matrix n n ℂ) :
    ∑ i, w i * frobSq (Z i - A) = (trace (variance w Z)).re + frobSq (wMean w Z - A) := by
  sorry

end HuoTam2026
