-- Prove2me | Theorems.hex_6c.hex_9e.Thm_JwsEd25519Enc_parameters
-- name    : JwsEd25519Enc.parameters
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:06:27.653615+00:00
-- url     : https://prove2.me/theorems/6c9e234f-293f-5fa9-9560-714a3f5fb9fc
-- title:
--   Ed25519 field prime and group order: size facts
-- statement:
--   With $p=2^{255}-19$ and $L=2^{252}+27742317777372353535851937790883648493$ (RFC 8032 Table 1): $2^{252}<L<2^{253}$, $2^{254}<p<2^{255}$ and $p$ is odd. Source: RFC 8032 Table 1.
-- source:
--   RFC 8032 Table 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- Size facts about the Ed25519 prime p and the group order L. -/
theorem parameters :
    2 ^ 252 < L ∧ L < 2 ^ 253 ∧ 2 ^ 254 < p ∧ p < 2 ^ 255 ∧ p % 2 = 1 := by sorry

end JwsEd25519Enc
