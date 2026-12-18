-- Prove2me | Theorems.hex_4e.hex_f2.Thm_JwsEmsaPkcs1_encode_spec
-- name    : JwsEmsaPkcs1.encode_spec
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:00:13.680918+00:00
-- url     : https://prove2.me/theorems/4ef21641-732d-587b-85ae-9a0e0c2077b3
-- title:
--   Shape of a successful EMSA-PKCS1-v1_5 encoding
-- statement:
--   **The shape of an EMSA-PKCS1-v1_5 encoding.** Under the hypotheses of the previous statement, if encoding of $M$ with intended length $\mathrm{emLen}$ succeeds with result $\mathrm{EM}$, then $\mathrm{EM}$ has exactly $\mathrm{emLen}$ octets, $t+11\le \mathrm{emLen}$, the padding string has $\mathrm{emLen}-t-3\ge 8$ octets, and
--   $$\mathrm{EM}=\texttt{00}\Vert\texttt{01}\Vert\texttt{ff}^{\mathrm{emLen}-t-3}\Vert\texttt{00}\Vert\mathrm{prefix}\Vert\mathrm{Hash}(M).$$
--   This is RFC 8017 section 9.2 steps 4 to 6. The $\texttt{DigestInfo}$ prefix is a parameter and is not parsed.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, sections 8.2.1, 8.2.2, 9.2

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

/-- RFC 8017 section 9.2: a successful encoding has length `emLen` and equals
`0x00 || 0x01 || PS || 0x00 || T` with `PS` consisting of `emLen - tLen - 3` octets `0xff`,
at least 8 of them, and `T = pfx ++ Hash M`, `tLen = pfx.length + hLen`. -/
theorem encode_spec (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (hLen : ℕ) (hH : ∀ M, (Hash M).length = hLen)
    (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) :
    EM.length = emLen ∧ pfx.length + hLen + 11 ≤ emLen ∧
    8 ≤ emLen - (pfx.length + hLen) - 3 ∧
    EM = [0x00, 0x01] ++ List.replicate (emLen - (pfx.length + hLen) - 3) (0xff : UInt8)
      ++ [0x00] ++ (pfx ++ Hash M) := by sorry

end JwsEmsaPkcs1
