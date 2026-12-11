-- Prove2me | Theorems.hex_7b.hex_67.Thm_CardinCollinsNagatsu2026_bernoulli_power
-- name    : CardinCollinsNagatsu2026.bernoulli_power
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:24:54.057366+00:00
-- url     : https://prove2.me/theorems/7b67009f-64c1-58a6-9df8-f65aeaf3130a
-- title:
--   Bernoulli power moment equals beta_l
-- statement:
--   For X Bernoulli with mean 1/N, E (X - 1/N)^l = beta_l.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2 (Powers of centered entries and Bernoulli comparison)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem bernoulli_power (N ℓ : ℕ) :
    bernExp (ι := Unit) (1 / (N : ℝ))
      (fun x => ((if x () then (1 : ℝ) else 0) - 1 / (N : ℝ)) ^ ℓ) = betaCoef N ℓ := by sorry

end CardinCollinsNagatsu2026
