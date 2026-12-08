-- Prove2me | Theorems.hex_bd.hex_50.Thm_CityNTRU_fone_correct
-- name    : CityNTRU.fone_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:59.495777+00:00
-- url     : https://prove2.me/theorems/bd5038ce-34a3-5515-bef0-0759ec9bc0d9
-- title:
--   Decryption with keys $f=1+pF$ and ciphertexts $h*s+p\,e+m$
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. Let $p,q\ge1$, $F,g,s,e,m$ integer polynomials, $f=1+pF$, $f_q$ with $f_q*f\equiv1\pmod q$, $h=p\,f_q*g\bmod q$ and $c=h*s+p\,e+m \bmod q$. If $$2\,\|p\,(s*g+f*e)+f*m\|_\infty<q,$$ then the centred lift of $f*c \bmod q$, reduced mod $p$, equals $m \bmod p$ (no inverse of $f$ mod $p$ is needed). For $e=0$ the ciphertext $c$ is the NTRUEncrypt ciphertext $s*h+m\bmod q$.
-- source:
--   cf. D. Stehlé, R. Steinfeld, Making NTRU as secure as worst-case problems over ideal lattices, EUROCRYPT 2011, https://eprint.iacr.org/2013/004 — decryption of the scheme with $f=1+pF$, there over $x^n+1$ (stated here in the cyclic ring); with $e=0$ this is the $f\equiv1 \bmod p$ variant of J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **Decryption for `f = 1 + p·F`** (the variant used in SS11, there over `x^n + 1`; with `e = 0` it is
NTRUEncrypt with `f ≡ 1 mod p`, where no inverse mod `p` is needed). Let `f = 1 + p·F`, `fq`
the inverse of `f` mod `q`, `h = p·fq * g mod q` and `c = h*s + p·e + m mod q`. If
`‖p·(s*g + f*e) + f*m‖_∞ < q/2`, then the centred lift of `f*c mod q`, reduced mod `p`,
is `m mod p`. -/
theorem fone_correct (N p q : ℕ) [NeZero N] [NeZero p] [NeZero q]
    (F g s e m : ZMod N → ℤ) (fq : ZMod N → ZMod q)
    (hfq : conv fq (red q (one + (p : ℤ) • F)) = one)
    (hsmall : 2 * normInf ((p : ℤ) • (conv s g + conv (one + (p : ℤ) • F) e) +
      conv (one + (p : ℤ) • F) m) < q) :
    red p (decA q (one + (p : ℤ) • F) (encSS p q (pubKey p q fq g) s e m)) = red p m ∧
    encSS p q (pubKey p q fq g) s 0 m = enc q (pubKey p q fq g) s m := by
  sorry

end CityNTRU
