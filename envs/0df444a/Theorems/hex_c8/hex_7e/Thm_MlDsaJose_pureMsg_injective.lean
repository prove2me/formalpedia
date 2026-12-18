-- Prove2me | Theorems.hex_c8.hex_7e.Thm_MlDsaJose_pureMsg_injective
-- name    : MlDsaJose.pureMsg_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:45:43.470866+00:00
-- url     : https://prove2.me/theorems/c87e4d15-909a-5279-84a1-a527ca4ae304
-- title:
--   The pure ML-DSA message format determines context and message
-- statement:
--   **The pure message format determines context and message.** If $c_1,M_1$ and $c_2,M_2$ are byte strings (each context at most $255$ bytes) that give the same $M'=0\,\|\,|c_i|\,\|\,c_i\,\|\,M_i$, then $c_1=c_2$ and $M_1=M_2$. The length byte makes the split unambiguous; without it, the pairs $(\texttt{a},\texttt{bc})$ and $(\texttt{ab},\texttt{c})$ would collide. Limits: this is a property of the byte format, not of the signature scheme; it says nothing about hash collisions in the scheme's internal use of $M'$.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

namespace MlDsaJose

/-- The pure ML-DSA message format is injective in `(ctx, M)`: the one-byte context length makes the split
between context and message unambiguous, so different pairs never produce the same `M'`. -/
theorem pureMsg_injective (c₁ c₂ M₁ M₂ x : List Byte)
    (h₁ : pureMsg c₁ M₁ = some x) (h₂ : pureMsg c₂ M₂ = some x) : c₁ = c₂ ∧ M₁ = M₂ := by sorry

end MlDsaJose
