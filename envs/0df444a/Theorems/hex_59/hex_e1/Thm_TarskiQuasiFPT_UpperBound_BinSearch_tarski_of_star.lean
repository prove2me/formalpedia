-- Prove2me | Theorems.hex_59.hex_e1.Thm_TarskiQuasiFPT_UpperBound_BinSearch_tarski_of_star
-- name    : TarskiQuasiFPT.UpperBound.BinSearch.tarski_of_star
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.668149+00:00
-- url     : https://prove2.me/theorems/59e1ca1e-9bfc-57df-b487-135402bc887c
-- title:
--   Tarski$(n,k)$ from Tarski$^*$ algorithms by binary search
-- statement:
--   Fix $n\ge1$, $k\ge0$ and bounds $B(d)$. Suppose that for every dimension $1\le d<k$ there is a deterministic decision tree that finds a solution of every monotone labelled function $f:[n]^d\to[n]^d\times\{\pm1\}$ (a point $x$ with $(x,0)\preceq f(x)$ or $f(x)\preceq(x,0)$) within $B(d)$ queries. Then there is a deterministic decision tree that finds a fixed point of every monotone $f:[n]^k\to[n]^k$ within
--
--   $$(\lfloor\log_2 n\rfloor+1)\sum_{d=0}^{k-1}\bigl(B'(d)+1\bigr),\qquad B'(0)=0,\ B'(d)=B(d)\ (d\ge1),$$
--
--   queries.
--
--   This is the folklore binary-search reduction behind Lemma 1 of the source: the last free coordinate is halved by solving one $\mathrm{Tarski}^*$ instance on the middle slice of the current box, and once it is pinned the search continues with the next coordinate. Summing over the dimensions $d<k$ replaces the single factor $\mathrm{Tarski}^*(n,k-1)$ of Lemma 1; since the bounds used later grow geometrically in $d$, the sum costs only a constant factor.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, Tarski Fixed Points in Quasi-FPT Queries, STOC 2027 submission #403, Lemma 1 (p. 3); Chen–Li, EC 2022, Lemma 3.2; Chen–Li–Yannakakis, arXiv:2604.00268, §1.2 (p. 3)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- (folklore binary search, Lemma 1 with the dimensions summed) -/
theorem BinSearch.tarski_of_star {n k : ℕ} (hn : 1 ≤ n) (B : ℕ → ℕ)
    (hB : ∀ d, 1 ≤ d → d < k → ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ f : Point n d → Point n d × Label, Monotone f →
        IsSolution f (T.eval f) ∧ T.queries f ≤ B d) :
    ∃ T : DecisionTree (Point n k) (Point n k) (Point n k),
      ∀ f : Point n k → Point n k, Monotone f →
        f (T.eval f) = T.eval f ∧
        T.queries f ≤ (Nat.log 2 n + 1) *
          ∑ d ∈ Finset.range k, ((if d = 0 then 0 else B d) + 1) := by sorry

end TarskiQuasiFPT.UpperBound
