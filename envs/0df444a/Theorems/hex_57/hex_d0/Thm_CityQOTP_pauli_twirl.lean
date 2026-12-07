-- Prove2me | Theorems.hex_57.hex_d0.Thm_CityQOTP_pauli_twirl
-- name    : CityQOTP.pauli_twirl
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:44.539458+00:00
-- url     : https://prove2.me/theorems/57d0cd2b-2cf9-5eb9-b607-e2830e19fd1d
-- title:
--   Pauli twirl: averaging over the $n$-qubit Pauli group gives $\operatorname{tr}(M)\,1/2^n$
-- statement:
--   (BR00, eq. (4).) For every $n\ge 0$ and every operator $M$ on $\mathbb{C}^{\{0,1\}^n}$,
--
--   $$\frac1{4^n}\sum_{a,b\in\{0,1\}^n}X^aZ^b\,M\,(X^aZ^b)^\dagger=\frac{\operatorname{tr}M}{2^n}\cdot 1 .$$
-- source:
--   Boykin–Roychowdhury, Optimal encryption of quantum bits, https://arxiv.org/abs/quant-ph/0003059, eq. (4)

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Pauli twirl** (BR00 eq. (4); the computation behind AMTW00 Theorem 4.1). Conjugating an
arbitrary `n`-qubit operator `M` by a uniformly random Pauli operator `X^a Z^b` gives
`(tr M / 2^n) · 1`. -/
theorem pauli_twirl {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        pauli a b * M * (pauli a b)ᴴ
      = (M.trace / (2 : ℂ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  sorry

end CityQOTP
