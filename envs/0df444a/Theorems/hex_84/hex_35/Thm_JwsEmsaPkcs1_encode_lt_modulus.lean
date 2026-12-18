-- Prove2me | Theorems.hex_84.hex_35.Thm_JwsEmsaPkcs1_encode_lt_modulus
-- name    : JwsEmsaPkcs1.encode_lt_modulus
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:02:02.979875+00:00
-- url     : https://prove2.me/theorems/8435125d-7c16-5d76-96c6-70111a7e7bec
-- title:
--   EMSA-PKCS1-v1_5 encoded message is below the modulus
-- statement:
--   **The encoded message is below the modulus.** If an encoding $\mathrm{EM}$ of intended length $\mathrm{emLen}$ is produced, then for every natural number $n\ge 256^{\mathrm{emLen}-1}$ (in particular every modulus of octet length $\mathrm{emLen}$) the integer $\mathrm{OS2IP}(\mathrm{EM})$ is smaller than $n$. The reason is the leading octet $\texttt{00}$, which keeps the value below $256^{\mathrm{emLen}-1}$. This is the range condition RSASP1 needs in RFC 8017 section 8.2.1 (message representative in $[0,n-1]$).
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, sections 8.2.1, 8.2.2, 9.2

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

/-- RFC 8017 sections 4.2 and 9.2: for every modulus `n` of octet length `emLen`
(only `256^(emLen-1) ≤ n` is used), `OS2IP(EM) < n` for a successful encoding. -/
theorem encode_lt_modulus (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) (n : ℕ) (hn : 256 ^ (emLen - 1) ≤ n) :
    os2ip EM < n := by sorry

end JwsEmsaPkcs1
