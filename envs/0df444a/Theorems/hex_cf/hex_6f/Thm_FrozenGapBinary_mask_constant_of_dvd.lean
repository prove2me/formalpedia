-- Prove2me | Theorems.hex_cf.hex_6f.Thm_FrozenGapBinary_mask_constant_of_dvd
-- name    : FrozenGapBinary.mask_constant_of_dvd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:06:28.381853+00:00
-- url     : https://prove2.me/theorems/cf6f6645-056b-599d-8984-13a1f99255e6
-- title:
--   A mixed binary mask cannot pass the clock-sum product test
-- statement:
--   Let $A,D,h,c$ be natural numbers with $A>0$, $D>1$, $\gcd(A,D)=1$ and $h>0$, and let $v_0,\dots,v_{h-1}\in\{0,1\}$. Put $w_i=A^{h-1-i}D^i$, $S=\sum_i w_i$ and $T=\sum_{v_i=1}w_i$. If $\gcd(c,S)<D$ and $S\mid cT$, then $v$ is constant. Proof: with $g=\gcd(c,S)$ we get $(S/g)\mid T$, so $gT=kS$ with $0\le k\le g<D$. Reducing modulo $D$ gives $T\equiv v_0A^{h-1}$ and $S\equiv A^{h-1}$; since $A$ is a unit modulo $D$, $D\mid gv_0-k$, which forces $k=gv_0$, so $T\in\{0,S\}$ and all $v_i$ agree because every weight is positive. This is the abstract joint-carry obstruction: a mixed binary mask cannot pass the product test when the common factor of the multiplier with the clock sum is below the denominator.
-- source:
--   Collatz frozen-gap project (private), binary joint-carry obstruction.

import Mathlib

namespace FrozenGapBinary
theorem mask_constant_of_dvd (A D h c : ℕ) (hA : 0 < A) (hD : 1 < D) (hAD : Nat.Coprime A D)
    (hh : 0 < h) (v : Fin h → Bool)
    (hsmall : Nat.gcd c (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) < D)
    (hdiv : (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) ∣
      c * ∑ i : Fin h, (if v i then A ^ (h - 1 - i.val) * D ^ i.val else 0)) :
    ∀ i j : Fin h, v i = v j := by sorry
end FrozenGapBinary
