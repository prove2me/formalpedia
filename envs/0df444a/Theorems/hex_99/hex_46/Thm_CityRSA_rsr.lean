-- Prove2me | Theorems.hex_99.hex_46.Thm_CityRSA_rsr
-- name    : CityRSA.rsr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:50.985382+00:00
-- url     : https://prove2.me/theorems/99469692-bceb-592e-bfd8-677e45e8192a
-- title:
--   Random self-reducibility of RSA
-- statement:
--   For every RSA key, every inverter $A$, and every fixed unit $y\in(\mathbb Z/n)^\times$, the fixed reduction `rsrRed A`, which runs $A$ on $y\cdot r^e$ for a uniform unit $r$ and multiplies the answer by $r^{-1}$, satisfies
--   $$\Pr[\mathrm{rsrRed}(A)(e,y)^e=y] = \mathrm{Adv}^{\mathrm{rsa}}(A).$$
--   So worst-case and average-case RSA inversion are equivalent.
-- source:
--   Standard; e.g. Goldwasser-Bellare, Lecture Notes on Cryptography

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Random self-reducibility.** For every key, inverter `A` and every fixed instance
`y ∈ (ZMod n)ˣ`, the fixed reduction `rsrRed A` inverts `y` with probability exactly the
average-case advantage of `A`. -/
theorem rsr (k : Key) (A : Inv k.n) (y : (ZMod k.n)ˣ) :
    succOn k (rsrRed A) y = advRSA k A := by sorry

end CityRSA
