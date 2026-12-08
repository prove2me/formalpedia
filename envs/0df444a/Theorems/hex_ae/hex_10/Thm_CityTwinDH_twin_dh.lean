-- Prove2me | Theorems.hex_ae.hex_10.Thm_CityTwinDH_twin_dh
-- name    : CityTwinDH.twin_dh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:14.344475+00:00
-- url     : https://prove2.me/theorems/ae10aed3-7260-5442-9739-fc164d3b05f8
-- title:
--   Strong twin Diffie–Hellman from CDH
-- statement:
--   Let $|G|=p$ be prime. For every $q_d$ and every strong twin DH adversary $A$, whose decision oracle $(\hat Y,\hat Z_1,\hat Z_2)\mapsto[\hat Z_1=\hat Y^{x_1}\wedge\hat Z_2=\hat Y^{x_2}]$ answers at most $q_d$ queries,
--   $$\mathrm{Adv}^{\mathrm{2dh}}_{q_d}(A)\le\mathrm{Adv}^{\mathrm{dh}}(\mathsf{twinRed}_{q_d}(A))+\frac{q_d}{p},$$
--   where $\mathsf{twinRed}$ is the fixed reduction that sets $X_1=X$, $X_2=g^s/X^r$, answers decision queries with the trapdoor test and outputs $Z_1$ if $A$'s output passes the test.
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, Theorem 3

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Strong twin DH from CDH** (Cash–Kiltz–Shoup, Theorem 3). In a group of prime order
`p`, for every strong twin DH adversary `A` (whose decision oracle answers at most `qd`
queries), `Adv2DH(A) ≤ AdvDH(twinRed A) + qd / p`, where `twinRed` is the fixed trapdoor-test
reduction. -/
theorem twin_dh (g : G) (hp : (Fintype.card G).Prime) (qd : ℕ) (A : StAdv (twinFam g)) :
    advStrong g (twinFam g) qd A ≤
      advCDH g (twinRed g qd A) + (qd : ℝ) / (Fintype.card G : ℝ) := by
  sorry

end CityTwinDH
