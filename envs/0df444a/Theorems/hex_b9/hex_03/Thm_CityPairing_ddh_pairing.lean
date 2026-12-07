-- Prove2me | Theorems.hex_b9.hex_03.Thm_CityPairing_ddh_pairing
-- name    : CityPairing.ddh_pairing
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:26.605694+00:00
-- url     : https://prove2.me/theorems/b903026a-d811-52a1-99fb-5fb13a57b469
-- title:
--   DDH is easy in a bilinear group
-- statement:
--   The pairing distinguisher $\mathrm{pairDDH}$, which accepts $(X,Y,Z)$ iff $e(X,Y)=e(P,Z)$, has DDH advantage exactly $1-1/p$: $$\bigl|\Pr_{a,b}[D(aP,bP,abP)=1]-\Pr_{a,b,c}[D(aP,bP,cP)=1]\bigr|=1-\frac1p.$$
-- source:
--   D. Boneh, B. Lynn, H. Shacham, Short Signatures from the Weil Pairing, ASIACRYPT 2001 / J. Cryptology 17(4), 2004, https://doi.org/10.1007/s00145-004-0314-9; D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **DDH is easy in a bilinear group (BLS04 §2, BF03 §3).** The pairing distinguisher
`pairDDH`, which accepts `(X, Y, Z)` iff `e(X, Y) = e(P, Z)`, has DDH advantage exactly
`1 - 1/p`. -/
theorem ddh_pairing {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    [DecidableEq GT] (B : BilinGroup p G GT) :
    advDDH B (pairDDH B) = 1 - 1 / (p : ℝ) := by sorry

end CityPairing
