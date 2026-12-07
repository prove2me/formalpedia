-- Prove2me | Theorems.hex_4e.hex_58.Thm_CityElGamal_eg_correct
-- name    : CityElGamal.eg_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:34.763161+00:00
-- url     : https://prove2.me/theorems/4e58570f-f97b-5921-858c-7545c2065ba5
-- title:
--   ElGamal is perfectly correct
-- statement:
--   For every finite commutative group $G$, $g\in G$, exponents $x,r\in\mathbb{Z}_{|G|}$ and message $m\in G$, decrypting the ElGamal encryption $(g^r,(g^x)^r m)$ of $m$ under $sk=x$ returns $m$.
-- source:
--   T. ElGamal, A public key cryptosystem and a signature scheme based on discrete logarithms, IEEE Trans. Inf. Theory 31(4), 1985, https://doi.org/10.1109/TIT.1985.1057074

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- ElGamal is perfectly correct. -/
theorem eg_correct {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (x r : Zq G) (m : G) :
    (EG g).dec ((EG g).keygen x).2 ((EG g).enc ((EG g).keygen x).1 m r) = some m := by sorry

end CityElGamal
