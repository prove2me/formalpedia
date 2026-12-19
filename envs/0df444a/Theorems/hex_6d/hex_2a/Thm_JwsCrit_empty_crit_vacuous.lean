-- Prove2me | Theorems.hex_6d.hex_2a.Thm_JwsCrit_empty_crit_vacuous
-- name    : JwsCrit.empty_crit_vacuous
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:32:58.801101+00:00
-- url     : https://prove2.me/theorems/6d2a1fc0-77d3-50aa-8a0f-c49d5dcad6fb
-- title:
--   An empty crit list is vacuously processable
-- statement:
--   For every $S$ and every header whose "crit" value is the empty list, the header is processable by $S$: an empty list imposes no requirement, which is why section 4.1.11 forbids producers to use it. No assumption that `crit` is present is made; if it is absent the same conclusion holds. Source: RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11).
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- An empty "crit" list is processable by every recipient: it carries no requirement. -/
theorem empty_crit_vacuous (sup : List String) (h : Header) (hempty : h.critValue = []) : processable sup h := by sorry

end JwsCrit
