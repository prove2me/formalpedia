-- Prove2me | Theorems.hex_67.hex_a3.Thm_JwsEcdsa_verify_neg_s_distinct
-- name    : JwsEcdsa.verify_neg_s_distinct
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:46:05.161482+00:00
-- url     : https://prove2.me/theorems/67a3e771-967f-5a10-a6c6-ff848390ccba
-- title:
--   For odd prime order the negated ECDSA signature is valid and different
-- statement:
--   **The negated ECDSA signature is a different valid signature (abstract group of odd prime order).** Under the assumptions of the previous statement, and with $n$ odd, if $(r,s)$ passes ECDSA verification for hash value $e$ and public key $Q$, then $(r,-s)$ also passes and $(r,-s)\ne(r,s)$. The two signatures differ because $s\ne0$ and $-s=s$ in $\mathbb Z/n$ would force $2s=0$, hence $s=0$ when $n$ is odd.
--
--   **Reading.** For NIST P-384 the group order $n$ is an odd prime and the $x$-coordinate satisfies $x_r(-X)=x_r(X)$, so a verifying signature $(r,s)$ on a message always has a second, distinct verifying signature $(r,n-s)$ on the same message and key. For $n=2$ the two coincide, so the oddness hypothesis cannot be dropped.
--
--   **Limits.** As for the previous statement: this is a property of the verification procedure in an abstract group of prime order, not an existential forgery, not a statement about low-$s$ rules, encodings, P-384 constants, nonces, side channels or any implementation.
-- source:
--   BIP-146 'Dealing with signature encoding malleability' (https://github.com/bitcoin/bips/blob/master/bip-0146.mediawiki), introduction: "ECDSA signatures are inherently malleable as taking the negative of the number S inside (modulo the curve order) does not invalidate it"; verification procedure: FIPS 186-5 section 6.4.2 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf); JOSE use: RFC 7518 section 3.4 (ES384)

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

theorem JwsEcdsa.verify_neg_s_distinct (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hodd : Odd n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P Q : G) (e r s : ZMod n)
    (hxr : ∀ X : G, xr (-X) = xr X)
    (h : JwsEcdsa.verify xr P Q e (r, s)) :
    JwsEcdsa.verify xr P Q e (r, -s) ∧ (r, -s) ≠ (r, s) := by sorry
