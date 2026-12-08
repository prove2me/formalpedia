-- Prove2me | Theorems.hex_ae.hex_ab.Thm_CityRegev_lhl
-- name    : CityRegev.lhl
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:11.03054+00:00
-- url     : https://prove2.me/theorems/aeabfcca-4925-57d5-a079-0eff0e75fc78
-- title:
--   Leftover hash lemma for subset sums of matrix rows over $\mathbb{Z}_q$
-- statement:
--   Let $q\ge 1$ and $k,m\ge 0$ be integers. For $A$ uniform in $\mathbb{Z}_q^{m\times k}$, $r$ uniform in $\{0,1\}^m$ and $u$ uniform in $\mathbb{Z}_q^k$, $$\mathrm{SD}\bigl((A,\,r^{\top}A),\,(A,u)\bigr)\le\tfrac12\sqrt{q^k/2^m}.$$ No primality assumption on $q$.
-- source:
--   cf. O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (the subset-sum claim in the security proof of the cryptosystem); R. Impagliazzo, L. Levin, M. Luby, Pseudo-random generation from one-way functions, STOC 1989, https://doi.org/10.1145/73007.73009 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- Leftover hash lemma for subset sums of matrix rows (cf. Regev 2005 and
Impagliazzo–Levin–Luby 1989): for uniform `A ∈ ℤ_q^{m×k}` and uniform `r ∈ {0,1}ᵐ`, the pair
`(A, r A)` is within statistical distance `(1/2)·√(q^k / 2^m)` of uniform. No assumption on
`q` beyond `q ≥ 1`. -/
theorem lhl (q k m : ℕ) [NeZero q] :
    sd (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → Bool) => (w.1, bvec w.2 ᵥ* w.1))
        (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin k → ZMod q) => w) ≤
      (1 / 2) * Real.sqrt ((q : ℝ) ^ k / 2 ^ m) := by sorry

end CityRegev
