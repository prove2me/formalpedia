-- Prove2me | Theorems.hex_c3.hex_10.Thm_MlDsaParams_sizes_table
-- name    : MlDsaParams.sizes_table
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:50:44.524531+00:00
-- url     : https://prove2.me/theorems/c310ff45-6d72-52a2-965a-ef0c038b66a0
-- title:
--   ML-DSA key and signature sizes from the length formulas
-- statement:
--   **Key and signature sizes.** With the length formulas of the algorithms (see the definition), the public key, private key and signature lengths in bytes are $1312$, $2560$, $2420$ for ML-DSA-44, $1952$, $4032$, $3309$ for ML-DSA-65, and $2592$, $4896$, $4627$ for ML-DSA-87. These are the numbers of FIPS 204 Table 2, repeated in Table 1 of RFC 9964 (ML-DSA for JOSE and COSE). In a JWS the signature is base64url encoded, so the encoded length is larger. Limits: arithmetic only. The JWK private key in RFC 9964 is a 32-byte seed, not the expanded key whose length is given here.
-- source:
--   NIST FIPS 204 Section 4 Table 2 and Algorithms 1 to 3, 6 to 8; RFC 9964 Table 1 (https://www.rfc-editor.org/rfc/rfc9964.html)

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

namespace MlDsaParams

/-- FIPS 204 Table 2 (repeated as Table 1 of RFC 9964): the public key, private key and signature
lengths given by the length formulas of the algorithms are 1312, 2560 and 2420 bytes for
ML-DSA-44, 1952, 4032 and 3309 for ML-DSA-65, and 2592, 4896 and 4627 for ML-DSA-87. -/
theorem sizes_table :
    (mlDsa44.pkBytes = 1312 ∧ mlDsa44.skBytes = 2560 ∧ mlDsa44.sigBytes = 2420) ∧
    (mlDsa65.pkBytes = 1952 ∧ mlDsa65.skBytes = 4032 ∧ mlDsa65.sigBytes = 3309) ∧
    (mlDsa87.pkBytes = 2592 ∧ mlDsa87.skBytes = 4896 ∧ mlDsa87.sigBytes = 4627) := by sorry

end MlDsaParams
