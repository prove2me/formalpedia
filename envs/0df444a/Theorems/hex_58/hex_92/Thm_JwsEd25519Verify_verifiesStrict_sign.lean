-- Prove2me | Theorems.hex_58.hex_92.Thm_JwsEd25519Verify_verifiesStrict_sign
-- name    : JwsEd25519Verify.verifiesStrict_sign
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:19:58.466618+00:00
-- url     : https://prove2.me/theorems/58928776-9375-58eb-8e20-c9c5770ddd24
-- title:
--   Ed25519: honest signatures satisfy [S]B = R + [k]A
-- statement:
--   For every hash function $H$ (no property assumed), secret scalar $s$, nonce $r$ and message $M$, the signature with $R=[r]B$, $A=[s]B$, $k=H(R\|A\|M)$ and $S=(r+ks)\bmod L$ passes the cofactorless verification of §5.1.7: the 64 octets parse, $R$ and $A$ decode, $S<L$, and $[S]B=R+[k]A$. The reduction mod $L$ is justified by $[L]B=(0,1)$ (`smul_L_B`).
-- source:
--   RFC 8032 section 5.1.7 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.7)

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- A signature made by `sign` satisfies the cofactorless verification equation. -/
theorem verifiesStrict_sign (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    VerifiesStrict H (encode (smul s B)) M (sign H s r M) := by sorry

end JwsEd25519Verify
