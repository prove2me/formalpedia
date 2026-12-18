-- Prove2me | Theorems.hex_bb.hex_f5.Thm_MlDsaRing_ofCoeffs_injective
-- name    : MlDsaRing.ofCoeffs_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:00:57.906624+00:00
-- url     : https://prove2.me/theorems/bbf5d62b-c2d2-5ecc-93f6-971dca534477
-- title:
--   A coefficient vector is determined by its class in R[X]/(X^n+1)
-- statement:
--   **Coefficient vectors determine ring elements.** For a nontrivial commutative ring $R$ and $n\ge1$, two coefficient vectors $a,b\in R^n$ that give the same element of $R[X]/(X^n+1)$ are equal. Together with the previous statement, the vector `negMul a b` is the only vector representing the product of $a$ and $b$ (a polynomial of degree below $n$ has a unique representative modulo the monic polynomial $X^n+1$). Limits: none beyond the hypotheses stated.
-- source:
--   NIST FIPS 204 Section 2.5 (the ring R_q)

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

namespace MlDsaRing

/-- A polynomial of degree below `n` is determined by its class in `R[X]/(X^n + 1)`, so the
coefficient vector of a product is unique. -/
theorem ofCoeffs_injective (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n] :
    Function.Injective (ofCoeffs R n) := by sorry

end MlDsaRing
