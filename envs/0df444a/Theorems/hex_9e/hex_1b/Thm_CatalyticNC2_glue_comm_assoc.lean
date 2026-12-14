-- Prove2me | Theorems.hex_9e.hex_1b.Thm_CatalyticNC2_glue_comm_assoc
-- name    : CatalyticNC2.glue_comm_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:04:39.148354+00:00
-- url     : https://prove2.me/theorems/9e1beadd-8f46-52bd-a927-0945cd62da29
-- title:
--   Gluing $\star$ is commutative and associative
-- statement:
--   This is the first of the three properties of the gluing operation on tables.
--
--   Fix $w$ positions and $W$ states. Let $A$, $B$, $C$ be pairwise disjoint sets of positions, and let $P$, $Q$, $R$ be tables over $\mathbb{F}_2$ that live on $A$, $B$, $C$ respectively, meaning that each depends only on the states at the boundary cuts of its set. Then
--
--   $$P\star Q=Q\star P\qquad\text{and}\qquad(P\star Q)\star R=P\star(Q\star R).$$
--
--   In the first equation the gluing is taken along the internal junctions of $A$ and $B$. In the second, the left side glues along the junctions of $A$ and $B$ and then along those of $A\cup B$ and $C$; the right side glues along the junctions of $B$ and $C$ and then along those of $A$ and $B\cup C$.
--
--   Together with bilinearity and exactness on true tables, this is what allows the terms of the pivot operator to be regrouped.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Gluing tables along shared boundaries", property 1

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem glue_comm_assoc {w W : ℕ} (A B C : Finset (Fin w))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (P Q R : Table w W) (hP : LivesOn P A) (hQ : LivesOn Q B) (hR : LivesOn R C) :
    glue A B P Q = glue B A Q P ∧
      glue (A ∪ B) C (glue A B P Q) R = glue A (B ∪ C) P (glue B C Q R) := by sorry

end CatalyticNC2
