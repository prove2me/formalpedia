-- Prove2me | Theorems.hex_a6.hex_eb.Thm_JwsCrit_unlisted_ignored
-- name    : JwsCrit.unlisted_ignored
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:32:07.138141+00:00
-- url     : https://prove2.me/theorems/a6eb3a47-82ff-5beb-8539-2ba7dcd2a7c6
-- title:
--   Adding an unrelated parameter name does not change processability
-- statement:
--   For every $S$, every header and every string $m\ne$ `crit`: putting $m$ in front of the list of parameter names, with the "crit" value unchanged, gives a header that is processable by $S$ exactly when the original is. Adding an unrelated parameter name does not change the decision, so unknown parameters that are not named in "crit" are ignored. Source: RFC 7515 §4 (all Header Parameters not defined by the specification, unless listed as critical, MUST be ignored when not understood) and §4.1.11.
-- source:
--   RFC 7515 section 4.1.11 (https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.11) and section 4

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- Adding a Header Parameter name other than "crit", with the "crit" value unchanged, does not
change whether a recipient can process the header. -/
theorem unlisted_ignored (sup : List String) (h : Header) (m : String) (hm : m ≠ "crit") :
    processable sup ⟨m :: h.names, h.critValue⟩ ↔ processable sup h := by sorry

end JwsCrit
