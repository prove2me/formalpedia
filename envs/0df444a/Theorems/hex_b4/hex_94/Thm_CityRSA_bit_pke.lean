-- Prove2me | Theorems.hex_b4.hex_94.Thm_CityRSA_bit_pke
-- name    : CityRSA.bit_pke
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:51.773545+00:00
-- url     : https://prove2.me/theorems/b4941c9d-e576-5647-84eb-497be5b341e3
-- title:
--   Hard-core-bit encryption from the RSA trapdoor permutation
-- statement:
--   For every RSA key and every predicate $h\colon \mathbb Z/n\to\{0,1\}$, encrypt a bit $b$ as $(x^e,\ h(x)\oplus b)$ for a uniform unit $x$, and decrypt $(c_1,c_2)$ as $h(c_1^d)\oplus c_2$. Then decryption is always correct, and for every CPA adversary $D$ the fixed predictor `cpaRed D`, which guesses $c\oplus D(y,c)$ for a uniform bit $c$, satisfies
--   $$\mathrm{Adv}^{\mathrm{cpa}}(D) = 2\,\mathrm{Adv}^{\mathrm{hc}}_h(\mathrm{cpaRed}(D)),$$
--   where $\mathrm{Adv}^{\mathrm{hc}}_h(B)=|\Pr[B(x^e)=h(x)]-\tfrac12|$.
-- source:
--   Goldwasser-Micali, JCSS 1984; Yao, FOCS 1982

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Hard-core-bit encryption.** For every key and every predicate `h`, bit encryption
`(x ^ e, h(x) ⊕ b)` decrypts correctly, and for every CPA adversary `D` its CPA advantage is
exactly twice the hard-core advantage of the fixed predictor `cpaRed D`. -/
theorem bit_pke (k : Key) (h : ZMod k.n → Bool) :
    (∀ (x : (ZMod k.n)ˣ) (b : Bool), bitDec k.d h (bitEnc k.e h x b) = b) ∧
      ∀ D : CPAAdv k.n, advCPA k h D = 2 * advHC k h (cpaRed D) := by sorry

end CityRSA
