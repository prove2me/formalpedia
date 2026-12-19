-- Prove2me | Theorems.hex_5d.hex_ed.Thm_JwsCompact_signingInput_injective
-- name    : JwsCompact.signingInput_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:16:44.414229+00:00
-- url     : https://prove2.me/theorems/5ded667f-4192-5ac9-b2cb-defdb86c5329
-- title:
--   The JWS Signing Input determines the header and the payload
-- statement:
--   For all byte lists $h,p,h',p'$, if the JWS Signing Inputs `encode h ++ "." ++ encode p` and `encode h' ++ "." ++ encode p'` are equal strings, then $h=h'$ and $p=p'$. So the string that is signed (or MACed) determines the header octets and the payload octets; there is no ambiguity about where the header ends. The reason is that an encoding contains no period. Source: RFC 7515 §2 (JWS Signing Input) and §5.1 step 5.
-- source:
--   RFC 7515 section 2 (JWS Signing Input, https://www.rfc-editor.org/rfc/rfc7515.html#section-2) and section 5.1 step 5

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- The JWS Signing Input determines the header octets and the payload octets. -/
theorem signingInput_injective (h p h' p' : List Byte)
    (e : signingInput h p = signingInput h' p') : h = h' ∧ p = p' := by sorry

end JwsCompact
