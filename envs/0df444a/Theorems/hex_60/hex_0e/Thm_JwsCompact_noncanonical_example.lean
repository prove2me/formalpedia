-- Prove2me | Theorems.hex_60.hex_0e.Thm_JwsCompact_noncanonical_example
-- name    : JwsCompact.noncanonical_example
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:15:18.054081+00:00
-- url     : https://prove2.me/theorems/600e3b33-5fcf-55f5-977b-9d4fdc30ea21
-- title:
--   The pad-bit check separates QQ from QR for the single byte 65
-- statement:
--   A concrete instance on the single byte $65$: the strict decoder rejects the two-character string `QR` (the symbol `R` has value $17$, whose low four bits $0001$ are not zero, so the final group has a nonzero pad bit); it decodes the two-character string `QQ` to the one byte $65$ ($4\cdot 16+\lfloor 16/16\rfloor=65$ and $16 \bmod 16=0$); and `encode [65]` is `QQ`. A lenient decoder that ignored pad bits would accept both `QR` and `QQ` for the same octet. This shows that the pad-bit check of the definition is not vacuous. Source: RFC 4648 §3.5.
-- source:
--   RFC 4648 section 3.5 (https://www.rfc-editor.org/rfc/rfc4648.html#section-3.5): a decoder MAY reject an encoding whose pad bits are not zero

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- One octet 65: `QQ` is its encoding and decodes back to it, while `QR` carries a nonzero pad bit and the strict decoder rejects it. -/
theorem noncanonical_example :
    decode ['Q', 'R'] = none ∧ decode ['Q', 'Q'] = some [65] ∧ encode [65] = ['Q', 'Q'] := by sorry

end JwsCompact
