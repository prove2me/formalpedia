-- Prove2me | Theorems.hex_71.hex_2f.Thm_CityPairing_bdh_cdh
-- name    : CityPairing.bdh_cdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:25.906192+00:00
-- url     : https://prove2.me/theorems/712f27a7-c296-57fb-b2db-8ba71fd7aa36
-- title:
--   BDH is no harder than CDH
-- statement:
--   For every CDH solver $A$ in $G$, the fixed reduction $\mathrm{bdhOfCdh}(A)$, which on $(X,Y,Z)$ outputs $e(A(X,Y),Z)$, satisfies $$\mathrm{Adv}^{\mathrm{cdh}}(A)\le\mathrm{Adv}^{\mathrm{bdh}}(\mathrm{bdhOfCdh}(A)).$$
-- source:
--   D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BDH is no harder than CDH in `G` (BF03 §3).** For every CDH solver `A`, the fixed
reduction `bdhOfCdh B A` (pair `A`'s answer on `(aP, bP)` with `cP`) solves BDH at least as
often as `A` solves CDH. -/
theorem bdh_cdh {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    (B : BilinGroup p G GT) (A : Adv (G × G) G) :
    advCDH B A ≤ advBDH B (bdhOfCdh B A) := by sorry

end CityPairing
