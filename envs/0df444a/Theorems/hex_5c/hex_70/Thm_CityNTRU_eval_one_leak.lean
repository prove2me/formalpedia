-- Prove2me | Theorems.hex_5c.hex_70.Thm_CityNTRU_eval_one_leak
-- name    : CityNTRU.eval_one_leak
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.157025+00:00
-- url     : https://prove2.me/theorems/5c70885a-1331-52f2-a288-47854fc6dfb2
-- title:
--   Evaluation at $x=1$: the ciphertext reveals $m(1) \bmod q$ when $r(1)=0$ or $g(1)=0$
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. Write $a(1)=\sum_ia_i$. For every $h$ over $\mathbb{Z}_q$ and integer $r,m$, the NTRUEncrypt ciphertext $e=r*h+m\bmod q$ satisfies $e(1)=r(1)\,h(1)+m(1)$ in $\mathbb{Z}_q$. Hence if $r(1)=0$ then $e(1)=m(1)\bmod q$; and if $g(1)=0$ then the same holds for the public key $h=p\,f_q*g\bmod q$, for every $f_q$ and $p$.
-- source:
--   cf. J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 — where the sample spaces have $g(1)=r(1)=0$ (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **Evaluation at `1` (cf. HPS98, where the sample spaces have `g(1) = r(1) = 0`).** For every
public key `h`, `e(1) = r(1)·h(1) + m(1) mod q`. Hence if `r(1) = 0`, or if the key was
generated with `g(1) = 0`, the ciphertext reveals `m(1) mod q`. -/
theorem eval_one_leak (N p q : ℕ) [NeZero N] [NeZero q]
    (h : ZMod N → ZMod q) (g r m : ZMod N → ℤ) (fq : ZMod N → ZMod q) :
    ev1 (enc q h r m) = ((ev1 r : ℤ) : ZMod q) * ev1 h + ((ev1 m : ℤ) : ZMod q) ∧
    (ev1 r = 0 → ev1 (enc q h r m) = ((ev1 m : ℤ) : ZMod q)) ∧
    (ev1 g = 0 → ev1 (enc q (pubKey p q fq g) r m) = ((ev1 m : ℤ) : ZMod q)) := by
  sorry

end CityNTRU
