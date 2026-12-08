-- Prove2me | Theorems.hex_73.hex_9e.Thm_CityGadget_gadget_decode
-- name    : CityGadget.gadget_decode
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:01.977781+00:00
-- url     : https://prove2.me/theorems/739efe16-75e0-5216-a427-96af7f9d4658
-- title:
--   LWE inversion for the gadget matrix, $q=2^k$
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. Let $s\in\mathbb{Z}_q^n$ and $e\in\mathbb{Z}_q^{nk}$, and write $\tilde e_p\in(-q/2,q/2]$ for the centred representative of $e_p$. If $|\tilde e_p|<q/4$ for every coordinate $p$, then the bit-by-bit decoder recovers $s$:
--
--   $$\mathrm{gDecode}(s^tG+e^t)=s.$$
--
--   The decoder works block by block: having found $a=s_i \bmod 2^t$, it reads bit $t$ of $s_i$ by testing whether $b_{(i,k-1-t)}-2^{k-1-t}a$ lies in $[q/4,3q/4)$.
--
--   This is the LWE inversion algorithm for the gadget matrix, to which inversion for a trapdoored matrix reduces.
--
--   **Formalization Note.** The hypothesis is `4 * (e p).valMinAbs.natAbs < 2 ^ k`. For $k\le 2$ it forces $e=0$.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **LWE inversion for the gadget matrix** (`q = 2^k`; cf. Micciancio–Peikert 2012, §4–5): if every error
coordinate has `|e| < q/4` (centred representative), the bit-by-bit decoder recovers `s`
exactly from `b = sᵗ G + eᵗ`. -/
theorem gadget_decode {n k : ℕ} (s : Fin n → Zq k) (e : Fin n × Fin k → Zq k)
    (he : ∀ p, 4 * (e p).valMinAbs.natAbs < 2 ^ k) :
    gDecode (s ᵥ* G n k + e) = s := by sorry

end CityGadget
