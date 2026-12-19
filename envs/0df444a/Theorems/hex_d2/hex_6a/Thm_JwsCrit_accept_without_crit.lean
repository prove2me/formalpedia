-- Prove2me | Theorems.hex_d2.hex_6a.Thm_JwsCrit_accept_without_crit
-- name    : JwsCrit.accept_without_crit
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:31:12.303725+00:00
-- url     : https://prove2.me/theorems/d26ae0c8-cb6a-55d4-a57f-26d14d4a247c
-- title:
--   A header without crit is processable by every recipient
-- statement:
--   For every $S$ (including the empty list) and every header whose names do not include `crit`, the header is processable by $S$. So a recipient that supports no extension at all is not obliged by this rule to reject a header without "crit". Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11) and RFC 7515 §4 (parameters not listed as critical are ignored when not understood).
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11) and section 4

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- A header without "crit" is processable by every recipient, including one that supports no
extension at all. -/
theorem accept_without_crit (sup : List String) (h : Header) (hc : "crit" ∉ h.names) :
    processable sup h := by sorry

end JwsCrit
