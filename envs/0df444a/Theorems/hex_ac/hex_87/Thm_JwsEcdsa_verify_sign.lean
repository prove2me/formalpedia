-- Prove2me | Theorems.hex_ac.hex_87.Thm_JwsEcdsa_verify_sign
-- name    : JwsEcdsa.verify_sign
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:04:40.946917+00:00
-- url     : https://prove2.me/theorems/ac872a5b-6301-5b37-8ab5-b30831038282
-- title:
--   Every ECDSA signature produced with nonzero r and s verifies (abstract group)
-- statement:
--   **Honestly generated ECDSA signatures verify (abstract group).** Let $G$ be a finite additive abelian group of prime order $n$, let $P\in G$ be nonzero (so $P$ generates $G$), let $x_r:G\to\mathbb Z/n$ be any function, let $e\in\mathbb Z/n$ be any hash value, and let the private key $d$ and the per-message secret $k$ be integers with $1\le d<n$ and $1\le k<n$. If signing with $(d,k,e)$ produces the pair $(r,s)$, that is, neither $r=x_r(k\cdot P)$ nor $s=k^{-1}(e+rd)$ is zero, then verification of $(r,s)$ against the public key $Q=d\cdot P$ accepts: $r\ne0$, $s\ne0$, the point $X=(e s^{-1})\cdot P+(r s^{-1})\cdot Q$ is not the identity, and $x_r(X)=r$.
--
--   The key point is that $X=k\cdot P$, which is not the identity because $P$ has prime order $n$ and $0<k<n$.
--
--   **Limits.** This is correctness over an abstract group of prime order, as in FIPS 186-5 section 6.4 and RFC 6979 section 2.4. It says nothing about NIST P-384 parameters, SHA-384 or hash truncation, nonce generation, the raw $R\Vert S$ versus DER encodings of RFC 7518 section 3.4, forgery resistance, or any deployed implementation. The hypothesis $1\le d$ is not needed for the conclusion and is kept to mirror the source's key range. For some choices of $x_r$ (for example the constant zero function) signing never produces a pair, and the statement then says nothing.
-- source:
--   FIPS 186-5 sections 6.4.1 and 6.4.2 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf); RFC 6979 section 2.4 (https://www.rfc-editor.org/rfc/rfc6979.html#section-2.4); JOSE use: RFC 7518 section 3.4 (ES384)

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

theorem JwsEcdsa.verify_sign (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P : G) (hP : P ≠ 0) (e : ZMod n)
    (d : ℕ) (hd0 : 1 ≤ d) (hdn : d < n) (k : ℕ) (hk0 : 1 ≤ k) (hkn : k < n)
    (r s : ZMod n) (hsign : JwsEcdsa.sign xr P e d k = some (r, s)) :
    JwsEcdsa.verify xr P (JwsEcdsa.publicKey P d) e (r, s) := by sorry
