-- Prove2me | Theorems.hex_a9.hex_c2.Thm_ConstTimeSurgeryHGP_Faithfulness_condition3_counterexample
-- name    : ConstTimeSurgeryHGP.Faithfulness.condition3_counterexample
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-14T22:12:43.412417+00:00
-- url     : https://prove2.me/theorems/a9c240c6-99c2-58a6-a34b-00b4487ed2cb
-- title:
--   Theorem 1, counterexample (corrected: fast surgery condition 3 needs the row premise)
-- statement:
--   There exist two-term based complexes $C_\bullet$ and $D_\bullet$ over $\mathbb F_2$, a three-term complex $G_\bullet$, a nonzero cycle $c\in\ker\partial_{C,1}$ of weight $4$, and a chain map $g:G_\bullet\to C_\bullet$ such that
--
--   - $\dim C_1=4$, $\dim C_0=1$, $\dim D_1=2$, and $\dim D_0=1$;
--   - $\dim G_1=4$, $\dim G_0=6$, and $\dim G_{-1}=3$;
--   - $g$ is a measurement gadget for $c$ satisfying conditions 1--4 of Lemma 1 with sparsity constant $w=3$; but
--   - the lifted map $g\otimes\mathrm{id}_D:(G\otimes D)_\bullet\to(C\otimes D)_\bullet$ does not satisfy fast surgery condition 3: two distinct degree-one basis cells have images with overlapping support.
--
--   The dimensions pin the $K_4$ witness: $C_1=\mathbb F_2^4\to C_0=\mathbb F_2$ has boundary $(1\ 1\ 1\ 1)$ and $c=1111$; $G_1,G_0,G_{-1}$ are the vertices, edges, and three independent triangle faces; the matching edges $12$ and $34$ both map to the sole check; and $D$ is the length-two repetition complex. Thus 1-sparsity of $g_1$ does not control the $G_0\otimes D_1$ block.
--
--   Differences from the source:
--   - correction: Proposition 6 says condition 3 follows from $g_1$ being 1-sparse, and Theorem 1 says the resulting ancillas satisfy all fast surgery conditions → Lean exhibits a finite gadget satisfying conditions 1--4 whose lift violates condition 3; reason: the two basis cells $12\otimes y$ and $34\otimes y$ have the same image for $y\in D_1$, so a row-weight premise on $g_0$ (or $D_1=0$) is necessary
-- source:
--   arXiv:2603.02157v1, Proposition 6 and Theorem 1, p. 13

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP.Faithfulness

open BasedComplex

/-- The condition-3 inference in Proposition 6 and Theorem 1
(arXiv:2603.02157v1, p. 13) is false without the additional row-weight premise used by the
published corrected theorem.  There are two-term complexes `C` and `D`, a nonzero cycle `c`,
and a three-term measurement gadget satisfying conditions 1--4 with `w = 3`, for which the
lifted map `g ⊗ id_D` does not have disjoint images on distinct degree-one basis cells.

The displayed dimensions pin the finite witness described in the source audit: `C` has four
bits and one check, `D` has two bits and one check, and `G` is the `K₄` gadget with four
vertices, six edges, and three triangle faces. -/
theorem condition3_counterexample :
    ∃ (C D G : BasedComplex) (c : C.Cell → ZMod 2) (g : ChainMap G C),
      IsTwoTerm C ∧ IsTwoTerm D ∧
      C.dimAt 1 = 4 ∧ C.dimAt 0 = 1 ∧
      D.dimAt 1 = 2 ∧ D.dimAt 0 = 1 ∧
      G.dimAt 1 = 4 ∧ G.dimAt 0 = 6 ∧ G.dimAt (-1) = 3 ∧
      C.IsCycle 1 c ∧ c ≠ 0 ∧ wt c = 4 ∧
      IsMeasurementGadget g c 3 ∧
      ¬ FastSurgeryCond3 (g.tensorId D) := by sorry

end ConstTimeSurgeryHGP.Faithfulness
