-- Prove2me | Theorems.hex_7b.hex_b9.Thm_CityNTRU_conv_ring
-- name    : CityNTRU.conv_ring
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.292912+00:00
-- url     : https://prove2.me/theorems/7bb9d747-bf96-5b1e-8f4a-50c39fb68bbd
-- title:
--   The convolution ring $\mathbb{Z}[x]/(x^N-1)$: ring laws for cyclic convolution
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. For every commutative semiring of coefficients and all $a,b,c$: $a*b=b*a$; $(a*b)*c=a*(b*c)$; $1*a=a$; $a*(b+c)=a*b+a*c$; $(x\,a)*b=x\,(a*b)$, where $(x\,a)_k=a_{k-1}$; and $(a*b)(1)=a(1)\,b(1)$, where $a(1)=\sum_ia_i$. For every $q$ and all integer $u,v$: $(u*v)\bmod q=(u\bmod q)*(v\bmod q)$ and $1\bmod q=1$.
-- source:
--   folklore; the ring in which J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 is set (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **The convolution ring.** Cyclic convolution on `ZMod N → α` is commutative and associative
with unit `one`, distributes over addition, commutes with multiplication by `x` (`rot`), and
evaluation at `1` is multiplicative; coefficientwise reduction mod `q` is multiplicative and
maps `one` to `one`. -/
theorem conv_ring (N : ℕ) [NeZero N] {α : Type*} [CommSemiring α] (a b c : ZMod N → α) :
    conv a b = conv b a ∧
    conv (conv a b) c = conv a (conv b c) ∧
    conv one a = a ∧
    conv a (b + c) = conv a b + conv a c ∧
    conv (rot a) b = rot (conv a b) ∧
    ev1 (conv a b) = ev1 a * ev1 b ∧
    (∀ (q : ℕ) (u v : ZMod N → ℤ),
      red q (conv u v) = conv (red q u) (red q v) ∧ red q (one : ZMod N → ℤ) = one) := by
  sorry

end CityNTRU
