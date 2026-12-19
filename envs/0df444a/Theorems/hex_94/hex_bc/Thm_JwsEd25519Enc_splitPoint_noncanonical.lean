-- Prove2me | Theorems.hex_94.hex_bc.Thm_JwsEd25519Enc_splitPoint_noncanonical
-- name    : JwsEd25519Enc.splitPoint_noncanonical
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:08:28.587193+00:00
-- url     : https://prove2.me/theorems/94bcfe5e-a7ae-5a9a-a2ee-42936b58c7b5
-- title:
--   Ed25519 point decoding rejects y at least p
-- statement:
--   For every integer $n<2^{256}$ whose value with bit 255 cleared, $n \bmod 2^{255}$, is at least $p$, the 32-octet little-endian string of $n$ is rejected: `splitPoint` returns nothing. This covers both values of the sign bit and the non-canonical $y$ in $[p,2^{255})$; since $2^{255}-p=19$ these are only the nineteen values $p,\dots,p+18$, each an alias of one of $0,\dots,18$. Source: RFC 8032 §5.1.3 step 1 ("If the resulting value is >= p, decoding fails").
-- source:
--   RFC 8032 section 5.1.3 step 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- A 32-octet string whose y-part is at least p is rejected at step 1, whatever the sign bit. -/
theorem splitPoint_noncanonical (n : ℕ) (h1 : p ≤ n % 2 ^ 255) (h2 : n < 2 ^ 256) :
    splitPoint (leBytes 32 n) = none := by sorry

end JwsEd25519Enc
