-- Prove2me | Theorems.hex_64.hex_1e.Thm_WatsonPseudodeterminism_MASeparation_LB_protocol_rectangles
-- name    : WatsonPseudodeterminism.MASeparation.LB.protocol_rectangles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:35.417279+00:00
-- url     : https://prove2.me/theorems/641e1ad3-1269-587e-9a68-8b0008817579
-- title:
--   A depth-$d$ protocol partitions a rectangle into $\le2^d$ rectangles
-- statement:
--   Let $P$ be a deterministic two-party protocol of depth $d$, $R=A\times B$ a rectangle and $b\in\{0,1\}$. Then the set of points of $R$ on which $P$ outputs $b$ is the disjoint union of at most $2^d$ subrectangles of $R$, on each of which $P$ outputs $b$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §3 and §4 ('Since P has depth d, P_1 ∩ R is partitioned into at most 2^d rectangles', pp. 9, 12)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- The 1-inputs (or 0-inputs) of a depth-d deterministic protocol inside a rectangle R are
partitioned into at most 2^d subrectangles of R. -/
theorem protocol_rectangles {X Y : Type} (P : Protocol X Y) (R : Rectangle X Y) (b : Bool) :
    ∃ L : List (Rectangle X Y), L.length ≤ 2 ^ P.depth ∧
      (∀ Q ∈ L, Subrectangle Q R) ∧
      (∀ Q ∈ L, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      L.Pairwise DisjointRectangles ∧
      (∀ p ∈ rectPoints R, P.eval p.1 p.2 = b → ∃ Q ∈ L, p ∈ rectPoints Q) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
