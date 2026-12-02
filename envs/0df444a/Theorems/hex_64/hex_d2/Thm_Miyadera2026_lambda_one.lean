-- Prove2me | Theorems.hex_64.hex_d2.Thm_Miyadera2026_lambda_one
-- name    : Miyadera2026.lambda_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:34:15.526172+00:00
-- url     : https://prove2.me/theorems/64d2e42e-c516-5fe6-a818-be32c288d8fc
-- title:
--   Lemma 7.4: the dominant eigenvalue (real part)
-- statement:
--   For real $|\theta|\le\pi/2$, the polynomial $x^4-x^2-2\cos\theta\,x-1$ has exactly one positive root $\lambda$ such that it is negative on $[0,\lambda)$ and positive on $(\lambda,\infty)$; at $\theta=0$, $\lambda=\varphi$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 7.4

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem lambda_one (θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) :
    ∃! l : ℝ, 0 < l ∧ l ^ 4 - l ^ 2 - 2 * Real.cos θ * l - 1 = 0 ∧
      (∀ x, l < x → 0 < x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1) ∧
      (∀ x, 0 ≤ x → x < l → x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1 < 0) ∧
      (θ = 0 → l = phi) := by sorry

end Miyadera2026
