-- Prove2me | Theorems.hex_8d.hex_3a.Thm_CardinCollinsNagatsu2026_power_reduction
-- name    : CardinCollinsNagatsu2026.power_reduction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:24:30.991771+00:00
-- url     : https://prove2.me/theorems/8d3a6fd8-927f-5716-8444-b278a2035b8d
-- title:
--   Power reduction: [s]^l = alpha_l [s] + beta_l
-- statement:
--   For N >= 1, every centered entry satisfies [s_e]^l = alpha_l [s_e] + beta_l = alpha_l s_e + (-1/N)^l.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, power-reduction identity (label eq:power-reduction)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem power_reduction {N : ℕ} (hN : 1 ≤ N) (e : Fin N × Fin N) (ℓ : ℕ) (g : Equiv.Perm (Fin N)) :
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * centered N (entry e) g + betaCoef N ℓ ∧
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * entry e g + (-1 / (N : ℝ)) ^ ℓ := by sorry

end CardinCollinsNagatsu2026
