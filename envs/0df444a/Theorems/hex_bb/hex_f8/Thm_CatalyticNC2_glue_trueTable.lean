-- Prove2me | Theorems.hex_bb.hex_f8.Thm_CatalyticNC2_glue_trueTable
-- name    : CatalyticNC2.glue_trueTable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:05:22.054266+00:00
-- url     : https://prove2.me/theorems/bbf8168a-aaf6-5b8b-aeff-c206d75c3061
-- title:
--   Gluing is exact on true tables: $T_A\star T_B=T_{A\cup B}$
-- statement:
--   This is the third of the three properties of the gluing operation on tables.
--
--   Let $M_0,\dots,M_{w-1}$ be $W\times W$ matrices over $\mathbb{F}_2$ and let $A$ and $B$ be disjoint sets of positions. Write $T_X$ for the joint transition table of a set $X$: on each maximal physical interval of $X$ the matrices are multiplied in increasing order of position, and the resulting entries are multiplied together. Then
--
--   $$T_A\star T_B=T_{A\cup B},$$
--
--   where the gluing sums over the state at every cut that has one neighbouring position in $A$ and the other in $B$.
--
--   This says that gluing true tables is matrix multiplication across the junctions, with no summation across the remaining gaps. It is what makes the all-true terms of the pivot operator equal to $T_X$.
--
--   **Formalization Note** The matrices are fixed; the source writes them as $M_i(h)$ for a hidden vector $h$, and the statement holds for each $h$ separately.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Gluing tables along shared boundaries", property 3

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem glue_trueTable {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (A B : Finset (Fin w)) (hAB : Disjoint A B) :
    glue A B (trueTable M A) (trueTable M B) = trueTable M (A ∪ B) := by sorry

end CatalyticNC2
