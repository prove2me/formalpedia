-- Prove2me | Theorems.hex_ab.hex_9b.Thm_JwsCrit_processable_registered_irrelevant
-- name    : JwsCrit.processable_registered_irrelevant
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:33:40.235199+00:00
-- url     : https://prove2.me/theorems/ab9be190-1883-5d6e-874f-e1cf0894cd06
-- title:
--   For a well-formed header only unregistered supported names matter
-- statement:
--   For every well-formed header and every list $S$: the header is processable by $S$ if and only if it is processable by the sublist of $S$ that keeps exactly the names that are not registered JWS names. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11): producers must not list names defined for JWS, so in a well-formed header only extension names are critical.
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- For a well-formed header, support for registered JWS names is irrelevant: only the supported
names that are not registered can matter. -/
theorem processable_registered_irrelevant (sup : List String) (h : Header) (hwf : wellFormed h) :
    processable sup h ↔ processable (sup.filter (fun n => n ∉ registered)) h := by sorry

end JwsCrit
