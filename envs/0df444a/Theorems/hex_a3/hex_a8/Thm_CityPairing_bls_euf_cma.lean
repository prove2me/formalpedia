-- Prove2me | Theorems.hex_a3.hex_a8.Thm_CityPairing_bls_euf_cma
-- name    : CityPairing.bls_euf_cma
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:24.024072+00:00
-- url     : https://prove2.me/theorems/a3a8c9ff-8494-5647-a407-e940e16cf249
-- title:
--   BLS signatures are EUF-CMA in the random-oracle model under CDH
-- statement:
--   For every bilinear group, finite message space $M$, signing budget $q_S$ and forger $F$ (any number of hash queries; the random oracle $H\colon M\to G$ is a uniformly random function; signing queries beyond $q_S$ are answered $0$): $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{BLS}}(F)\le e\,(q_S+1)\cdot\mathrm{Adv}^{\mathrm{cdh}}(\mathrm{blsRed}(q_S+1,q_S,F)),$$ where $\mathrm{blsRed}$ is the fixed Coron-style reduction: on $(X,Y)=(aP,bP)$ it runs $F$ with public key $X$, programs $H(m)=Y+r(m)P$ with probability $1/(q_S+1)$ and $H(m)=r(m)P$ otherwise, signs with $r(m)X$, and outputs $\sigma^*-r(m^*)X$.
-- source:
--   D. Boneh, B. Lynn, H. Shacham, Short Signatures from the Weil Pairing, ASIACRYPT 2001 / J. Cryptology 17(4), 2004, https://doi.org/10.1007/s00145-004-0314-9; J.-S. Coron, On the Exact Security of Full Domain Hash, CRYPTO 2000, https://doi.org/10.1007/3-540-44598-6_14

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BLS signatures are EUF-CMA in the random-oracle model under CDH (BLS04 Theorem 3.2).**
For every bilinear group, finite message space `M`, signing budget `qS` and forger `F`
(any number of hash queries), the forgery probability of `F` is at most `e · (qS + 1)` times
the CDH advantage of the fixed reduction `blsRed B (qS + 1) qS F`. -/
theorem bls_euf_cma {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    {M : Type} [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (qS : ℕ)
    (F : OAdv G (M ⊕ M) G (M × G)) :
    advBLS B qS F ≤ Real.exp 1 * (qS + 1) * advCDH B (blsRed B (qS + 1) qS F) := by sorry

end CityPairing
