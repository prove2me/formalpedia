-- Prove2me | Theorems.hex_64.hex_8a.Thm_CityRSA_fac_red
-- name    : CityRSA.fac_red
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:50.650615+00:00
-- url     : https://prove2.me/theorems/648a3819-caa8-5c23-bcdd-6a39c10c4c6c
-- title:
--   RSA hardness implies factoring hardness (exact reduction)
-- statement:
--   For every RSA key and every factoring algorithm $F$ for its modulus $n$, the fixed inverter `facRed F` runs $F$; if $F$ outputs a nontrivial factor $g$ of $n$ it computes $d'=e^{-1}\bmod \operatorname{lcm}(g-1,n/g-1)$ and outputs $y^{d'}$, and otherwise it outputs $0$. Then
--   $$\mathrm{Adv}^{\mathrm{rsa}}(\mathrm{facRed}(F)) = \mathrm{Adv}^{\mathrm{fac}}(F).$$
-- source:
--   Rivest-Shamir-Adleman, CACM 1978

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **RSA ⇒ factoring.** For every key and every factoring algorithm `F`, the fixed
inverter `facRed F` succeeds exactly as often as `F` factors: `Adv^rsa(facRed F) = Adv^fac(F)`. -/
theorem fac_red (k : Key) (F : Fac k.n) : advRSA k (facRed F) = advFAC k F := by sorry

end CityRSA
