-- Prove2me | Theorems.hex_bf.hex_0e.Thm_MlDsaJose_pureMsg_empty
-- name    : MlDsaJose.pureMsg_empty
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:43:28.176342+00:00
-- url     : https://prove2.me/theorems/bf0e4c0a-64bf-5990-88a8-7314f78047f8
-- title:
--   ML-DSA with the empty JOSE context signs 0x00 0x00 followed by the message
-- statement:
--   **Empty context.** For every byte string $M$, the pure ML-DSA message for the empty context is $0\,\|\,0\,\|\,M$, that is, $M$ preceded by the two bytes $0\mathrm{x}00\ 0\mathrm{x}00$. RFC 9964 Section 5 requires the context to be empty for ML-DSA-44, ML-DSA-65 and ML-DSA-87 in JOSE, so this is the byte string that the internal algorithms sign and verify for a JWS. Limits: bytes, not bits; no claim about the signing algorithm.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

namespace MlDsaJose

/-- ML-DSA message format (FIPS 204 Algorithm 2 line 10, Algorithm 3 line 5): with the empty context that RFC 9964
requires for JOSE, the message passed to the internal algorithms is the message preceded by the two bytes `0x00 0x00`. -/
theorem pureMsg_empty (M : List Byte) : pureMsg [] M = some (0 :: 0 :: M) := by sorry

end MlDsaJose
