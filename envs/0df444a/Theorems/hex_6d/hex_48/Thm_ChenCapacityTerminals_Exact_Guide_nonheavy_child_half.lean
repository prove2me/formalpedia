-- Prove2me | Theorems.hex_6d.hex_48.Thm_ChenCapacityTerminals_Exact_Guide_nonheavy_child_half
-- name    : ChenCapacityTerminals.Exact.Guide.nonheavy_child_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:11:04.936138+00:00
-- url     : https://prove2.me/theorems/6d486765-dfa0-5907-a11b-2ad3915dc128
-- title:
--   Section 2.1 / Lemma 2.3: a nonheavy child has at most half of its merged parent
-- statement:
--   This is the size-doubling fact behind the merge forest of Section 2.1, used in Lemma 2.3.
--
--   Let a merge node be the disjoint union of its children's parts $\{P_i\}_{i\in\mathcal C}$. Let $H\in\mathcal C$ be a heavy child, that is, a child of maximum cardinality ($|P_i|\le|P_H|$ for all $i$), and let $C\ne H$ be any other child. Then
--   $$2\,|P_C|\le\Bigl|\bigcup_{i\in\mathcal C}P_i\Bigr| .$$
--
--   In the paper, "every merge node inherits the representative of a child of maximum original cardinality, called its heavy child". In Lemma 2.3, "two strictly nested mixed targets $A\subsetneq B$ satisfy $|B|\ge 2|A|$ because the smaller is a nonheavy child and its parent lies in $B$".
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.1 ('Every merge node inherits the representative of a child of maximum original cardinality, called its heavy child') and Section 2.3, proof of Lemma 2.3 ('|B| ≥ 2|A| because the smaller is a nonheavy child and its parent lies in B').

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

open Finset in
theorem nonheavy_child_half {α ι : Type} [DecidableEq α] [DecidableEq ι] (children : Finset ι) (part : ι → Finset α)
    (hdisj : ∀ i ∈ children, ∀ j ∈ children, i ≠ j → Disjoint (part i) (part j))
    (H C : ι) (hH : H ∈ children) (hC : C ∈ children) (hne : C ≠ H)
    (hheavy : ∀ i ∈ children, (part i).card ≤ (part H).card) :
    2 * (part C).card ≤ (children.biUnion part).card := by sorry

end ChenCapacityTerminals.Exact.Guide
