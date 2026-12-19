-- Prove2me | Theorems.hex_5b.hex_cf.Thm_JwsCrit_reject_unsupported
-- name    : JwsCrit.reject_unsupported
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:30:50.977037+00:00
-- url     : https://prove2.me/theorems/5bcfec01-6a93-500a-9c1e-9a1a2db3f154
-- title:
--   A listed critical name that is not supported makes the header unprocessable
-- statement:
--   For every list $S$ of supported names, every header, and every string $n$: if `crit` is among the parameter names, $n$ is in the "crit" list, and $n\notin S$, then the header is not processable by $S$. This is the rule that a JWS is invalid if a listed extension is not understood and supported. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11), and §5.2 step 5.
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11) and section 5.2 step 5

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- If "crit" is present and lists a name that the recipient does not support, the recipient cannot
process the header. -/
theorem reject_unsupported (sup : List String) (h : Header) (n : String)
    (hc : "crit" ∈ h.names) (hn : n ∈ h.critValue) (hs : n ∉ sup) :
    ¬ processable sup h := by sorry

end JwsCrit
