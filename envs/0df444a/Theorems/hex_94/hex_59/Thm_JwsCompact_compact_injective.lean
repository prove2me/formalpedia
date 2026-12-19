-- Prove2me | Theorems.hex_94.hex_59.Thm_JwsCompact_compact_injective
-- name    : JwsCompact.compact_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:20:44.051809+00:00
-- url     : https://prove2.me/theorems/94598c05-5161-57dc-87d3-28007c22b1d7
-- title:
--   The compact serialization determines the header, payload and signature
-- statement:
--   For all byte lists $h,p,s,h',p',s'$, if `compact h p s = compact h' p' s'` then $h=h'$, $p=p'$ and $s=s'$: the compact serialization determines the header, the payload and the signature octets. Source: RFC 7515 §7.1.
-- source:
--   RFC 7515 section 7.1 (https://www.rfc-editor.org/rfc/rfc7515.html#section-7.1)

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- The compact serialization determines the header, the payload and the signature. -/
theorem compact_injective (h p s h' p' s' : List Byte)
    (e : compact h p s = compact h' p' s') : h = h' ∧ p = p' ∧ s = s' := by sorry

end JwsCompact
