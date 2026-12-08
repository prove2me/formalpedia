-- Prove2me | Theorems.hex_bf.hex_b6.Thm_CityGadget_gadget_bitDecomp
-- name    : CityGadget.gadget_bitDecomp
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:01.992753+00:00
-- url     : https://prove2.me/theorems/bfb611d0-256d-5bbd-ba46-338d0b85ecda
-- title:
--   Bit decomposition is a right inverse of the gadget matrix
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. For $u\in\mathbb{Z}_q^n$ let $G^{-1}(u)\in\mathbb{Z}^{nk}$ be the vector whose $(i,j)$ entry is the $j$-th bit of the representative of $u_i$ in $[0,q)$. Then
--
--   $$G\cdot G^{-1}(u)=u \pmod q\qquad\text{and}\qquad G^{-1}(u)\in\{0,1\}^{nk}.$$
--
--   This is the preimage algorithm for the gadget matrix; it is used to build short preimages for a trapdoored matrix.
--
--   **Formalization Note.** `bitDecomp` uses `Nat.testBit` on `ZMod.val`; the vector is cast to $\mathbb{Z}_q$ by `castVec`. Degenerate $n=0$ or $k=0$ are allowed.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **Bit decomposition is a right inverse of the gadget matrix** (cf. Micciancio–Peikert 2012, §4–5): for every
`u ∈ ℤ_q^n`, `q = 2^k`, the vector `G⁻¹(u) = bitDecomp u` is binary and `G · G⁻¹(u) = u`. -/
theorem gadget_bitDecomp {n k : ℕ} (u : Fin n → Zq k) :
    G n k *ᵥ castVec k (bitDecomp u) = u ∧
      ∀ p, bitDecomp u p = 0 ∨ bitDecomp u p = 1 := by sorry

end CityGadget
