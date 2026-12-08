-- Prove2me | Theorems.hex_a9.hex_bc.Thm_CityLyu_extract_nonzero
-- name    : CityLyu.extract_nonzero
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:43.870373+00:00
-- url     : https://prove2.me/theorems/a9bc44b6-af70-5eca-91aa-503b6e67b2ad
-- title:
--   The extracted vector is nonzero with probability about $1/2$
-- statement:
--   Let $q\ge1$, $A\in\mathbb{Z}_q^{n\times m}$, and let $S$ be uniform over the $m\times k$ integer matrices with entries in $[-d,d]$. For every function $E$ mapping the public key $T=AS \bmod q$ to a pair $(\Delta z,\Delta c)\in\mathbb{Z}^m\times\mathbb{Z}^k$ (no restriction on $E$), $$\Pr_S\bigl[\Delta c\ne0\ \wedge\ \Delta z=S\,\Delta c\bigr]\le\frac12+\frac{k\,q^n}{2\,(2d+1)^m}.$$ In the SIS reduction $\Delta z=z-z^\prime$ and $\Delta c=c-c^\prime$ come from two accepting transcripts, and the event is that the extracted vector $\Delta z-S\Delta c$ is zero.
-- source:
--   cf. V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 — the step of the security proof showing that the extracted vector is nonzero with probability at least about $1/2$, by the second-preimage argument; V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- The extracted vector is nonzero with probability about `1/2` (information-theoretic core of the
SIS reduction). Let the secret `S` be uniform over all `m × k` integer matrices with entries in
`[-d, d]`, and let `E` be ANY function (no efficiency or other restriction) that from the public
key `T = A S` outputs a pair `(Δz, Δc)` — in the reduction, `Δz = z - z'` and `Δc = c - c'` come
from two accepting transcripts. Then the probability that `Δc ≠ 0` and nevertheless
`Δz = S Δc` (so that the extractor's output `Δz - S Δc` is zero) is at most
`1/2 + k q^n / (2 (2d+1)^m)`. -/
theorem CityLyu.extract_nonzero {n m k q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q))
    (d : ℕ) (E : Matrix (Fin n) (Fin k) (ZMod q) → (Fin m → ℤ) × (Fin k → ℤ)) :
    CityLyu.prob (CityLyu.keys m k d)
        (fun S => (E (CityLyu.pk A (Matrix.of S))).2 ≠ 0 ∧
          (E (CityLyu.pk A (Matrix.of S))).1
            = (Matrix.of S).mulVec (E (CityLyu.pk A (Matrix.of S))).2)
      ≤ 1 / 2 + (k : ℚ) * (q : ℚ) ^ n / (2 * (2 * (d : ℚ) + 1) ^ m) := by sorry
