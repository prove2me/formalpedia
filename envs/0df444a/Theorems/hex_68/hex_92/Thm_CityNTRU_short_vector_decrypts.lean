-- Prove2me | Theorems.hex_68.hex_92.Thm_CityNTRU_short_vector_decrypts
-- name    : CityNTRU.short_vector_decrypts
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.368574+00:00
-- url     : https://prove2.me/theorems/6892071d-dc94-5443-a32e-64d05339cb3a
-- title:
--   Any short vector of the NTRU lattice is a decryption key
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. NTRUEncrypt with parameters $N,p,q\ge1$: the public key is $h=p\,f_q*g \bmod q$, a message $m$ is encrypted with blinding polynomial $r$ as $e=r*h+m \bmod q$, and decryption computes the centred lift $a$ of $f*e \bmod q$ and returns $f_p*a \bmod p$. Let $h$ be an arbitrary polynomial over $\mathbb{Z}_q$ (not necessarily a public key) and $f',g',r,m$ integer polynomials. If $(f',p\,g')\in L_h$, i.e. $p\,g'\equiv f'*h\pmod q$, if $f_p*f'\equiv1\pmod p$, and if $2\,\|p\,(r*g')+f'*m\|_\infty<q$, then decrypting $e=r*h+m\bmod q$ with the key $(f',f_p)$ returns $m\bmod p$. $f'$ need not be invertible mod $q$.
-- source:
--   cf. D. Coppersmith, A. Shamir, Lattice attacks on NTRU, EUROCRYPT 1997 — the observation that any sufficiently short lattice vector serves as a decryption key (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **Any short lattice vector is a decryption key (CS97).** For an arbitrary public key `h`,
if `(f', p·g')` lies in the NTRU lattice `L_h`, `f'` is invertible mod `p` with inverse `fp`,
and `‖p·r*g' + f'*m‖_∞ < q/2`, then decrypting `e = r*h + m mod q` with `(f', fp)` returns
`m mod p`. -/
theorem short_vector_decrypts (N p q : ℕ) [NeZero N] [NeZero p] [NeZero q]
    (h : ZMod N → ZMod q) (f' g' r m : ZMod N → ℤ) (fp : ZMod N → ZMod p)
    (hL : (f', (p : ℤ) • g') ∈ latticeSet q h)
    (hfp : conv fp (red p f') = one)
    (hsmall : 2 * normInf ((p : ℤ) • conv r g' + conv f' m) < q) :
    dec p q f' fp (enc q h r m) = red p m := by
  sorry

end CityNTRU
