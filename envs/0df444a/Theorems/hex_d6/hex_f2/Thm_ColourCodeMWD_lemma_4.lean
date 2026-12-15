-- Prove2me | Theorems.hex_d6.hex_f2.Thm_ColourCodeMWD_lemma_4
-- name    : ColourCodeMWD.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:41.898346+00:00
-- url     : https://prove2.me/theorems/d6f2a5ab-5820-5c28-82a0-5812aa02bcc0
-- title:
--   Lemma 4 — every cover of the multi-colour crossing subgadget has at least four errors meeting the syndrome box
-- statement:
--   Let $E$ be a finite error-set of the boundary-free colour code whose syndrome agrees with the multi-colour crossing subgadget (Figure 8a) at every node of the syndrome box: a box node is a defect of $\partial E$ iff it is a defect of the subgadget. Then at least four errors of $E$ meet (contain) a node of the syndrome box.
--
--   Differences from the source:
--   - generalization: any cover (exact or otherwise) of a multi-colour crossing subgadget → any finite error-set whose syndrome agrees with the subgadget's defects on the ten nodes of the syndrome box (nodes outside the box unconstrained); reason: every cover in the paper's sense generates a syndrome containing the subgadget with all other defects at distance ≥ 2 from the box (p. 13), so it agrees on the box; the proof's case analysis (Figure 9) uses only box nodes
--   - encoding: the subgadget and box drawn in Figures 8a and 9 → explicit coordinates: box = 10 nodes, defects = red (i,i) for i = −4..3 and green (−3,5), (−2,3), (−1,1), (2,−2), (4,−3), (6,−4); reason: transcription of the figures at 300–600 dpi; the box holds three red defects in a row and one green defect at distance one, and every other defect is at distance ≥ 2 from the box, as p. 13 states
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Lemma 4, p. 13

import Mathlib
import Definitions.hex_e6.hex_ad.Def_ColourCodeMWD_CrossingSubgadget

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-- Walters–Turner, arXiv:2603.04234v1, Lemma 4, p. 13. Every finite error-set `E` covering
the multi-colour crossing subgadget — i.e. whose syndrome agrees with the subgadget's
defects at every node of the syndrome box — has at least four errors meeting a node of the
syndrome box. -/
theorem lemma_4 (E : Finset Triangle)
    (hE : ∀ p ∈ syndromeBox, p ∈ syndromeOf E ↔ p ∈ crossingSubgadget) :
    4 ≤ (E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty)).card := by sorry

end ColourCodeMWD
