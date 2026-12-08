-- Prove2me | Theorems.hex_8e.hex_2f.Thm_CityGSW_dec_correct
-- name    : CityGSW.dec_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:05.845056+00:00
-- url     : https://prove2.me/theorems/8e2fbbfb-b97e-5ef9-bd4d-9a5c1d18024d
-- title:
--   Decryption correctness for a bit when $4B<q$
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. Let $k\ge1$, $t_{i_0}=1$ for some row $i_0$, and let $C$ be a $B$-noisy encryption of a bit $b$ under $t$ with $4B<q$. Then decryption returns $b$: the representative in $[0,q)$ of the coordinate $(i_0,k-1)$ of $t^{\mathsf T}C$ lies in $[q/4,3q/4)$ if and only if $b=1$.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (decryption for $q$ a power of two) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Decryption correctness** (`q = 2^k`, `k ≥ 1`; cf. Gentry–Sahai–Waters 2013): if
`t i₀ = 1` and `C` encrypts the bit `b` under `t` with error at most `B`, where `4 B < q`, then
thresholding coordinate `(i₀, k-1)` of `tᵗ C` returns `b`. -/
theorem dec_correct {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (t : ι → Zq k) (i₀ : ι) (ht : t i₀ = 1) (C : CT ι k) (b : Bool) (B : ℕ)
    (h : Noisy t C (bitq k b) B) (hB : 4 * B < 2 ^ k) :
    decBit hk t i₀ C = b := by sorry

end CityGSW
