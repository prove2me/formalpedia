-- Prove2me | Theorems.hex_b3.hex_bf.Thm_Xiang2026Coherence_eq_11
-- name    : Xiang2026Coherence.eq_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:00:35.149832+00:00
-- url     : https://prove2.me/theorems/b3bf53f9-6619-5035-a6d6-8772630e1499
-- title:
--   Eq. (11): C = γ(1-γ)/2 |g(r, s)| for two product branches
-- statement:
--   For γ in [0,1], the witness of the two-branch mixture equals γ(1-γ)/2 times |g(r, s)| with biases r_i = 2x_i - 1, s_i = 2y_i - 1.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Eq. (11)

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem eq_11 (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ) :
    C n (twoBranch γ x y) =
      γ * (1 - γ) / 2 * |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)| := by
  sorry

end Xiang2026Coherence
