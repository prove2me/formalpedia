-- Prove2me | Theorems.hex_9f.hex_3e.Thm_IdentifyControl_SCY_decoderY
-- name    : IdentifyControl.SCY.decoderY
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:30.45672+00:00
-- url     : https://prove2.me/theorems/9f3e01fd-3550-54a1-bd42-de3dc3ad8dcd
-- title:
--   Dividing the size of an identifying set for $Y$ by $\ell$ is polynomial-time
-- statement:
--   The decoding step of the strengthened Theorem 6.2 is computable in polynomial time.
--
--   There is a polynomial-time computable map $D$ that, given the encoding of a Set Cover instance $I$ with $n$ points followed by a separator and a bit string $y$, outputs the unary number
--
--   $$
--   \left\lfloor \frac{\#\{ i : y_i = 1 \}}{\ell} \right\rfloor, \qquad \ell = \lceil \log_2 n\rceil^2 + 1 .
--   $$
--
--   Applied to the characteristic vector of an identifying set $S$ for $Y_I$, it returns $\lfloor |S|/\ell \rfloor$, which by the pigeonhole step of the proof of Theorem 6.2 is at least the size of the set cover extracted from $S$ and at most $|S|/\ell$.
--
--   **Formalization Note** Unary output `List Unit`, tagged input pair as in `CookPvsNP`; `lY I.n` is $\ell$ from `IdentifyControl_SetCoverY`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 6.2 and its proof, pp. 18-19 (PDF 19-20), pigeonhole step (division by l), variant with l := k^2+1

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_37.hex_40.Def_IdentifyControl_SetCoverY

set_option autoImplicit false

namespace IdentifyControl.SCY

open SetCoverThreshold.SetCover

theorem decoderY : ∃ D : List (Option (Option Bool ⊕ Sym)) → List Unit,
    CookPvsNP.PolyTimeComputable D ∧ ∀ (I : SCInstance) (y : List Bool),
      D (I.encode.map (some ∘ Sum.inl) ++ none :: (encBits y).map (some ∘ Sum.inr)) =
        List.replicate (y.count true / lY I.n) () := by sorry

end IdentifyControl.SCY
