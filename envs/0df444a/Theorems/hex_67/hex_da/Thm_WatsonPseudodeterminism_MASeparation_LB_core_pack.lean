-- Prove2me | Theorems.hex_67.hex_da.Thm_WatsonPseudodeterminism_MASeparation_LB_core_pack
-- name    : WatsonPseudodeterminism.MASeparation.LB.core_pack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.062585+00:00
-- url     : https://prove2.me/theorems/67da5476-da2f-5bdc-93f4-45705541bca5
-- title:
--   Core packing step for the slice distribution $U_z$
-- statement:
--   Let $h=100\lceil\log_2n\rceil$, $n\ge2^{10}$, $m\le n$. Let $s$ be a structure, $R\subseteq S^{a,b}$ a rectangle and $z\in\{0,1\}^m$ agreeing with $c$. Then there is a family $\mathcal Q$ of pairwise disjoint subrectangles of $R$ with
--   $$\sum_{Q\in\mathcal Q}|Q_z|\ge 0.991\,|R_z|,$$
--   and for each $Q\in\mathcal Q$ a structure $s'\supseteq s$ (extending $s$), with $z$ agreeing with $c'$ and $Q\subseteq S^{a',b'}$, such that both marginals of the uniform distribution on $Q_z$ are $0.8$-dense on the free blocks of $s'$, and
--   $$|Q_z|\ \ge\ \tfrac1{200}\,2^{-(2h-4)(w'-w)}\,|R_z|,$$
--   where $w,w'$ are the widths of $s,s'$.
--
--   This is the GLMWZ packing algorithm run on the distribution $U_z$ (uniform on $R_z$): repeatedly fix an overly likely value of a non-dense marginal on a set of blocks $I$, together with each typical value of the other side, while the remaining mass stays above a threshold ($1/200$ at the top level, $2^{-9}/n$ below).
-- source:
--   Göös–Lovett–Meka–Watson–Zuckerman, Rectangles are nonnegative juntas, SIAM J. Comput. 45(5) 2016 (ECCC TR14-147), §2.4.1, Lemma 18 and Figure 2 (pp. 13-15), with the top-level tweak described in Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, p. 7

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- GLMWZ16 Lemma 18 (core packing step) for the slice distribution U_z, relative to a
structure s: a packing of R by subrectangles whose slice marginals are 0.8-dense on their free
blocks, covering 0.991 of R_z, each of mass at least (1/200)·2^{-(2h-4)Δw}|R_z|. -/
theorem core_pack (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (s : GadgetStructure (gadgetLength n) m) (R : GadgetRectangle (gadgetLength n) m)
    (hR : Subrectangle R s.rectangle) (z : Fin m → Bool) (hz : s.Agrees z) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) m),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.991 : ℝ) * ((slice R z).card : ℝ) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) m, Extends s s' ∧ s'.Agrees z ∧
        Subrectangle Q s'.rectangle ∧ SliceDense 0.8 Q s' z ∧
        (1 / 200 : ℝ) * (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * ((s'.width : ℝ) - s.width))) *
          ((slice R z).card : ℝ) ≤ ((slice Q z).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
