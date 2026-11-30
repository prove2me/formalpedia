-- Prove2me | Theorems.hex_91.hex_79.Thm_LL_IwaniecSqfree1122_iwaniec_zeta_real_upper1122
-- name    : LL_IwaniecSqfree1122.iwaniec_zeta_real_upper1122
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:20:40.711149+00:00
-- url     : https://prove2.me/theorems/9179e915-28aa-4261-80ff-87cd95f1a766
-- title:
--   Upper bound $\zeta(\sigma)\le\sigma/(\sigma-1)$ for real $\sigma>1$
-- statement:
--   For every real $\sigma>1$, $\sum_{n\ge0}1/n^{\sigma}\le\sigma/(\sigma-1)$, where the $n=0$ term is $1/0^{\sigma}=0$, so the sum is $\zeta(\sigma)$.
-- source:
--   H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23 (1974), page 103, the bound for zeta used before display (16).

import Mathlib

open Finset Real

namespace LL_IwaniecSqfree1122
theorem iwaniec_zeta_real_upper1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by sorry
end LL_IwaniecSqfree1122
