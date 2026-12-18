-- Prove2me | Theorems.hex_89.hex_64.Thm_IdentifyControl_SCY_encoderY
-- name    : IdentifyControl.SCY.encoderY
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:27.931757+00:00
-- url     : https://prove2.me/theorems/8964aded-e65f-53c2-9213-f7e0d4a4e3c5
-- title:
--   The set $Y$ (with $\ell = k^2+1$ copies) is computable in polynomial time
-- statement:
--   The construction of the set $Y$ is a polynomial-time reduction.
--
--   There is a polynomial-time computable map $G$ that, given the encoding of a Set Cover instance $I$ (ground set $\{0,\dots,n-1\}$, sets $T_0,\dots,T_{r-1}$), outputs the encoding of the explicitly listed vector set
--
--   $$
--   G(\langle I \rangle) = \langle Y_I \rangle ,
--   $$
--
--   where $Y_I$ is the variant of the source's set $X$ with $\ell = \lceil \log_2 n\rceil^2 + 1$ copies of each point vector and the vectors $\bar x^h$ only for the codes $h < n$ and $h = 2^j$.
--
--   Since $\ell$ and the number of codes are polynomial in the input size, $Y_I$ has polynomial size, and this theorem says it can also be written down in polynomial time. This is the first half of the reduction in the strengthened Theorem 6.2.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable`; the instance encoding is `SCInstance.encode` and the output is `ExplicitInst.enc` of `gadgetY I` from `IdentifyControl_SetCoverY`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 6.2 and its proof, pp. 18-19 (PDF 19-20), construction of X with l := k^2+1 (variant, see IdentifyControl_SetCoverY)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_37.hex_40.Def_IdentifyControl_SetCoverY

set_option autoImplicit false

namespace IdentifyControl.SCY

open SetCoverThreshold.SetCover

theorem encoderY : ∃ G : List (Option Bool) → List Sym, CookPvsNP.PolyTimeComputable G ∧
    ∀ I : SCInstance, G I.encode = (gadgetY I).enc := by sorry

end IdentifyControl.SCY
