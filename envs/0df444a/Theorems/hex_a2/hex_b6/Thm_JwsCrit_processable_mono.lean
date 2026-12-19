-- Prove2me | Theorems.hex_a2.hex_b6.Thm_JwsCrit_processable_mono
-- name    : JwsCrit.processable_mono
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:31:38.84456+00:00
-- url     : https://prove2.me/theorems/a2b634be-4e86-5e54-b922-dcd87f13e38a
-- title:
--   Supporting more extensions never makes a recipient reject more
-- statement:
--   If every name of $S$ is also in $S'$, and a header is processable by $S$, then it is processable by $S'$. Supporting more extensions never makes a recipient reject more. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11).
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- A recipient that supports more extensions can process everything that a smaller one can. -/
theorem processable_mono (sup sup' : List String) (h : Header)
    (hsub : ∀ n, n ∈ sup → n ∈ sup') (hp : processable sup h) : processable sup' h := by sorry

end JwsCrit
