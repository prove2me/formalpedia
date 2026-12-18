-- Prove2me | Theorems.hex_6d.hex_d3.Thm_IdentifyControl_Hub_decoderH
-- name    : IdentifyControl.Hub.decoderH
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:28.556369+00:00
-- url     : https://prove2.me/theorems/6dd325dd-0325-5ee7-89d8-28484f900c7f
-- title:
--   Dividing the size of an identifying set by $N L$ is polynomial-time
-- statement:
--   The decoding step of the corrected reduction is computable in polynomial time.
--
--   For every fixed $N \ge 1$ there is a polynomial-time computable map $D$ that, given the code of a Set Cover instance $I$ with $n \ge 1$ points followed by a separator and a bit string $y$, outputs the unary number
--
--   $$
--   \left\lfloor \frac{\#\{i : y_i = 1\}}{N \cdot L} \right\rfloor, \qquad L = N n .
--   $$
--
--   Applied to the incidence vector of an identifying set $S$ of the hub gadget, it returns $\lfloor |S| / (NL) \rfloor$, which lies between the minimum vertex cover size and $|S|/(NL)$.
--
--   **Formalization Note** Unary output `List Unit` on the tagged input pair, as in the decoders of Theorem 6.2.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12), pigeonhole step (division by the number of copies), variant for the hub gadget

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_96.hex_b9.Def_IdentifyControl_HubGadget

set_option autoImplicit false

namespace IdentifyControl.Hub

open SetCoverThreshold.SetCover

theorem decoderH (N : ℕ) (hN : 0 < N) : ∃ D : List (Option (Option Bool ⊕ Sym)) → List Unit,
    CookPvsNP.PolyTimeComputable D ∧ ∀ (I : SCInstance) (y : List Bool), 0 < I.n →
      D (I.encode.map (some ∘ Sum.inl) ++ none :: (encBits y).map (some ∘ Sum.inr)) =
        List.replicate (y.count true / (N * numL N I)) () := by sorry

end IdentifyControl.Hub
