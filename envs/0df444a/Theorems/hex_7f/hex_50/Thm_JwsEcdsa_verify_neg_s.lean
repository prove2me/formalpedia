-- Prove2me | Theorems.hex_7f.hex_50.Thm_JwsEcdsa_verify_neg_s
-- name    : JwsEcdsa.verify_neg_s
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:45:39.626112+00:00
-- url     : https://prove2.me/theorems/7f501370-9717-5cdd-af07-46b5cb1ffbad
-- title:
--   A verifying ECDSA signature (r,s) stays valid with s negated (abstract group)
-- statement:
--   **Negating $s$ keeps an ECDSA signature valid (abstract group).** Let $G$ be a finite additive abelian group of prime order $n$, let $x_r:G\to\mathbb Z/n$ be a function with $x_r(-X)=x_r(X)$ for every $X\in G$, let $P,Q\in G$ and let $e,r,s\in\mathbb Z/n$. Suppose $(r,s)$ passes ECDSA verification for hash value $e$ against the public key $Q$: $r\ne0$, $s\ne0$, the point $X=(e s^{-1})\cdot P+(r s^{-1})\cdot Q$ is not the identity, and $x_r(X)=r$. Then $(r,-s)$ passes as well: $-s\ne0$, and the point computed for $(r,-s)$ is $-X$, which is not the identity and has $x_r(-X)=x_r(X)=r$.
--
--   **Reading.** On a Weierstrass curve the negative of a point $(x,y)$ is $(x,-y)$, so the $x$-coordinate map satisfies $x_r(-X)=x_r(X)$; this is why a signature $(r,s)$ and $(r,n-s)$ are both accepted for the same message and key. The hypothesis is explicit here because the abstract definition of $x_r$ in the ECDSA model is an arbitrary function. Without it the conclusion fails, and for $x_r$ chosen adversarially there are verifying pairs whose negation does not verify.
--
--   **Limits.** This is a statement about the verification procedure of FIPS 186-5 section 6.4.2 in an abstract group of prime order. It shows that verification does not enforce a unique encoding of the signature (strong unforgeability fails for the verifier as modelled); it is not a forgery of a signature on a new message and it is not an existential-unforgeability statement. It says nothing about "low-$s$" normalization rules, DER versus the raw $R\Vert S$ form of RFC 7518 section 3.4, NIST P-384 parameters, nonce generation, side channels or any implementation.
-- source:
--   BIP-146 'Dealing with signature encoding malleability' (https://github.com/bitcoin/bips/blob/master/bip-0146.mediawiki), introduction: "ECDSA signatures are inherently malleable as taking the negative of the number S inside (modulo the curve order) does not invalidate it"; verification procedure: FIPS 186-5 section 6.4.2 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf); JOSE use: RFC 7518 section 3.4 (ES384)

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

theorem JwsEcdsa.verify_neg_s (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P Q : G) (e r s : ZMod n)
    (hxr : ∀ X : G, xr (-X) = xr X)
    (h : JwsEcdsa.verify xr P Q e (r, s)) :
    JwsEcdsa.verify xr P Q e (r, -s) := by sorry
