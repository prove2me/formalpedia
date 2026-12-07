-- Prove2me | Theorems.hex_af.hex_cc.Thm_CityElGamal_cdh_le_ow
-- name    : CityElGamal.cdh_le_ow
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:48.456486+00:00
-- url     : https://prove2.me/theorems/afcc79c4-5239-5780-af98-2e32d583cf1f
-- title:
--   One-wayness of ElGamal ⇒ CDH (with equality)
-- statement:
--   For every CDH adversary $C$ (no assumption on $g$),
--   $$\mathrm{Adv}^{\mathrm{cdh}}_g(C) = \mathrm{Adv}^{\mathrm{ow}}_g(\mathsf{owOfCDH}(C)),$$
--   where the fixed inverter on $(X,(c_1,c_2))$ outputs $c_2\cdot C(X,c_1)^{-1}$.
-- source:
--   T. ElGamal, A public key cryptosystem and a signature scheme based on discrete logarithms, IEEE Trans. Inf. Theory 31(4), 1985, https://doi.org/10.1109/TIT.1985.1057074; D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, Chapter 11 (hashed ElGamal / ElGamal in the random-oracle model from CDH; one-time CCA-secure DEMs and KEM/DEM hybrid encryption), https://toc.cryptobook.us

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- One-wayness of ElGamal ⇒ CDH, with equality: every CDH adversary `C` has exactly the
OW advantage of the fixed inverter `owOfCDH C`. -/
theorem cdh_le_ow {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (C : CDHAdv G) :
    advCDH g C = advOW g (owOfCDH C) := by sorry

end CityElGamal
