-- Prove2me | Theorems.hex_4d.hex_69.Thm_CityPairing_bf_pub_cpa
-- name    : CityPairing.bf_pub_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:25.153563+00:00
-- url     : https://prove2.me/theorems/4d69ffb8-0511-5d40-acbf-874c44b97901
-- title:
--   BasicPub is IND-CPA in the random-oracle model under BDH
-- statement:
--   For every adversary $A$ against the public-key scheme BasicPub (public key $(sP,Q)$ with $Q$ uniform in $G$; $H_2\colon G_T\to W$ a uniformly random function; at most $q_H\ge1$ answered $H_2$-queries): $$\bigl|\Pr[A\Rightarrow1\mid b=0]-\Pr[A\Rightarrow1\mid b=1]\bigr|\le q_H\cdot\mathrm{Adv}^{\mathrm{bdh}}(\mathrm{pubRed}(q_H,A)),$$ where $\mathrm{pubRed}$ is the fixed reduction that on $(aP,bP,cP)$ runs $A$ with public key $(aP,bP)$, challenge $(cP,V)$ for uniform $V$, its own random function as $H_2$, and outputs a uniformly chosen logged $H_2$-query.
-- source:
--   D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BasicPub is IND-CPA in the random-oracle model under BDH (BF03 Lemma 4.3).** For every
adversary `A` (at most `qH` answered `H₂`-queries), the distinguishing advantage is at most
`qH` times the BDH advantage of the fixed reduction `pubRed qH A`, which outputs a uniformly
chosen `H₂`-query of `A`. -/
theorem bf_pub_cpa {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (B : BilinGroup p G GT) (qH : ℕ) [NeZero qH]
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :
    advPub B qH A ≤ qH * advBDH B (pubRed qH A) := by sorry

end CityPairing
