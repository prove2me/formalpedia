-- Prove2me | Theorems.hex_97.hex_f7.Thm_MlDsaJose_pureMsg_ne_prehashMsg
-- name    : MlDsaJose.pureMsg_ne_prehashMsg
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:47:37.40282+00:00
-- url     : https://prove2.me/theorems/97f7d112-1ba1-50eb-aff0-3c0442155f2a
-- title:
--   Pure ML-DSA and HashML-DSA messages never coincide
-- statement:
--   **Pure and pre-hash messages never coincide.** For any contexts $c_1,c_2$ (at most $255$ bytes), message $M$, OID bytes and digest bytes, the pure message $0\,\|\,|c_1|\,\|\,c_1\,\|\,M$ is a different byte string from the pre-hash message $1\,\|\,|c_2|\,\|\,c_2\,\|\,\mathrm{OID}\,\|\,\mathrm{PH}_M$, because the first byte is $0$ in one and $1$ in the other. This is the domain separation of FIPS 204 Section 5.4 between ML-DSA and HashML-DSA. Limits: the statement is about the formatted bytes; it does not model the signing algorithms or any security notion.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

namespace MlDsaJose

/-- Domain separation between ML-DSA and HashML-DSA (FIPS 204 Algorithms 2 and 4): a pure message `M'` is never
equal to a pre-hash message, because the first byte is `0` for pure and `1` for pre-hash. -/
theorem pureMsg_ne_prehashMsg (c₁ c₂ M oid ph x : List Byte) (h : pureMsg c₁ M = some x) :
    prehashMsg c₂ oid ph ≠ some x := by sorry

end MlDsaJose
