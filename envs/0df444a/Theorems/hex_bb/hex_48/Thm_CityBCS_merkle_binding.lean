-- Prove2me | Theorems.hex_bb.hex_48.Thm_CityBCS_merkle_binding
-- name    : CityBCS.merkle_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:08.696781+00:00
-- url     : https://prove2.me/theorems/bb4825c6-4111-5de7-8389-b60ef199374d
-- title:
--   Merkle commitments are binding in the random-oracle model
-- statement:
--   Let $R$ be a finite set and $G:R\times R\to R$ a uniformly random compression function. For every adversary making at most $q$ queries to $G$, the probability that it outputs a root $rt$, a position $b\in\{0,1\}^d$ and two valid openings $(v,s)$, $(v',s')$ of position $b$ against $rt$ with $v\ne v'$ is at most
--   $$\frac{T(T-1)/2}{|R|},\qquad T=q+2d,$$
--   where $T$ counts the adversary's queries and the $2d$ evaluations of the two path verifications.
-- source:
--   R. Merkle, A Certified Digital Signature, CRYPTO 1989, https://doi.org/10.1007/0-387-34805-0_21; A. Chiesa, E. Yogev, Building Cryptographic Proofs from Hash Functions, 2024, https://snargsbook.org (Merkle commitment binding in the ROM; folklore)

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Merkle binding in the ROM.** For a uniform random compression `G : R × R → R`, every
adversary making at most `q` queries opens some position of a depth-`d` tree to two
different values with probability at most `T(T − 1)/(2|R|)`, where `T = q + 2d` counts
the adversary's queries and the `2d` evaluations of the two path verifications. -/
theorem merkle_binding {R : Type} [Fintype R] [DecidableEq R] (d q : ℕ)
    (A : OAdv Unit (R × R) R (R × (Fin d → Bool) × (R × (Fin d → R)) × (R × (Fin d → R))))
    (hA : A.Bounded q) :
    advMerkleBind A ≤
      (((q + 2 * d : ℕ) : ℝ) * ((q + 2 * d : ℕ) - 1 : ℝ) / 2) / Fintype.card R := by
  sorry

end CityBCS
