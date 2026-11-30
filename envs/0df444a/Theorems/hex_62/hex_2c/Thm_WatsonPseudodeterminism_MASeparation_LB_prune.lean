-- Prove2me | Theorems.hex_62.hex_2c.Thm_WatsonPseudodeterminism_MASeparation_LB_prune
-- name    : WatsonPseudodeterminism.MASeparation.LB.prune
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.528934+00:00
-- url     : https://prove2.me/theorems/622ce5b5-093a-5afc-a2fb-3ee679236cca
-- title:
--   Pruning step: from slice-density to uniform density
-- statement:
--   Let $h=100\lceil\log_2n\rceil$, $n\ge2^{10}$, $m\le n$, let $Q=A\times B$ be a rectangle, $s$ a structure and $z\in\{0,1\}^m$, and suppose both marginals of the uniform distribution on $Q_z$ are $0.8$-dense on the free blocks of $s$. Then there are $A'\subseteq A$ and $B'\subseteq B$, both (uniformly) $0.6$-dense on the free blocks of $s$, with
--   $$|(A'\times B')_z|\ \ge\ (1-2^{-20})\,|Q_z|.$$
--
--   The sets $A',B'$ are obtained by repeatedly forbidding a value on a set of blocks that is too likely under the uniform distribution on the current set; the slice mass lost is controlled by the $0.8$-density of the slice marginals.
-- source:
--   Göös–Lovett–Meka–Watson–Zuckerman, Rectangles are nonnegative juntas, SIAM J. Comput. 45(5) 2016 (ECCC TR14-147), §2.4.2, Lemma 19 and Claim 21 (pp. 15-16)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- GLMWZ16 Lemma 19 (pruning step): a rectangle whose slice marginals are 0.8-dense on the
free blocks of s contains a subrectangle whose sides are uniformly 0.6-dense there and which keeps
all but a 2^{-20} fraction of the slice. -/
theorem prune (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (Q : GadgetRectangle (gadgetLength n) m) (s : GadgetStructure (gadgetLength n) m)
    (z : Fin m → Bool) (hQ : SliceDense 0.8 Q s z) :
    ∃ A' B' : Finset (BlockInput (gadgetLength n) m), A' ⊆ Q.1 ∧ B' ⊆ Q.2 ∧
      BlockDense 0.6 A' (freeSet s) ∧ BlockDense 0.6 B' (freeSet s) ∧
      (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((slice Q z).card : ℝ) ≤ ((slice (A', B') z).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
