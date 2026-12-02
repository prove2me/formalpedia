-- Prove2me | Theorems.hex_b2.hex_fb.Thm_CityGT_one_way
-- name    : CityGT.one_way
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:56.575875+00:00
-- url     : https://prove2.me/theorems/b2fb4dcd-03b8-5340-9f83-fdf5a8779ff4
-- title:
--   Random permutations are one-way against advice
-- statement:
--   In the setting of the compression bound, if moreover $16N\le g^2$, then
--   $$\Pr_\pi\big[\,m\le|\mathrm{Inv}_A(\mathrm{adv}(\pi),\pi)|\,\big]\le\frac{2^a}{2^g}.$$
-- source:
--   R. Gennaro, L. Trevisan, Lower Bounds on the Efficiency of Generic Cryptographic Constructions, FOCS 2000, https://eprint.iacr.org/2000/017 (random permutations are one-way against non-uniform oracle circuits of size 2^{n/5}, by compression); journal version with Y. Gertner, J. Katz, SIAM J. Comput. 35(1), 2005, https://doi.org/10.1137/S0097539704443276.

import Definitions.hex_87.hex_17.Def_CityGT

namespace CityGT

/-- **Random permutations are one-way against advice.** In the setting of `compress`, if
moreover `16 N ≤ g²`, the probability that `A` inverts at least `m` points is at most
`2^a / 2^g`. -/
theorem one_way {X : Type} [Fintype X] [DecidableEq X] {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) (hN : 16 * Fintype.card X ≤ g ^ 2) :
    probPerm (fun π => m ≤ (inverted A (adv π) π).card) ≤ (2 : ℝ) ^ a / 2 ^ g := by sorry

end CityGT
