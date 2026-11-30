-- Prove2me | Theorems.hex_c7.hex_58.Thm_FullHolant_Supplement_lemma_F_6_5_coset_card
-- name    : FullHolant.Supplement.lemma_F_6_5_coset_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:26.870121+00:00
-- url     : https://prove2.me/theorems/c7582013-b9e4-5a0c-b368-f5c778b09b26
-- title:
--   Section F.6.5.3 — $|L_\pi|=2^{|\pi|}$; a matching coset has $2^{|V|/2}$ points
-- statement:
--   This is the cardinality statement for the supports of $B_N$ from Section F.6.5.3.
--
--   Let $\pi$ be a partition of a finite set $V$ into nonempty blocks, and let
--   $$L_\pi=\operatorname{span}_{\mathbb F_2}\{\mathbf 1_C:\ C\in\pi\}$$
--   be the space of unions of blocks. Then:
--
--   1. $|L_\pi|=2^{|\pi|}$, so every coset $a+L_\pi$ has $2^{|\pi|}$ elements;
--   2. if every block is a pair, that is, $\pi$ is a perfect matching $M$, then $2|M|=|V|$ and
--   $$|L_M|=2^{|V|/2}.$$
--
--   In Section F.6.5.3, every nonzero member of $B_N(V)$ is a product of nonsingular binaries on a perfect matching $M$. Its support $a+L_M$ therefore has cardinality $2^{|V|/2}$. The arity-six and matching-pencil arguments compare such supports by their sizes; for instance, in Lemma F.6.20 two proper sub-cosets can cover a matching coset only if each has exactly half of its points.
--
--   **Formalization Note.** Elements of $L_\pi$ are represented as finite sets, namely the unions $\bigcup S$ of subfamilies $S\subseteq\pi$, written `π.parts.powerset.image (fun S => S.sup id)`. Partitions are Mathlib `Finpartition V`, whose blocks are nonempty.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Section F.6.5.3 ('For the resulting perfect matching M, its support is a + L_M, is complement-closed, and has cardinality 2^{|V|/2}.'), p.F-42 (PDF p.60); L_pi from Section F.6.5.1, p.F-40.

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_5_coset_card {α : Type} [DecidableEq α] {V : Finset α} (π : Finpartition V) :
    (π.parts.powerset.image (fun S => S.sup id)).card = 2 ^ π.parts.card ∧
    ((∀ C ∈ π.parts, C.card = 2) →
      2 * π.parts.card = V.card ∧
      (π.parts.powerset.image (fun S => S.sup id)).card = 2 ^ (V.card / 2)) := by sorry

end FullHolant.Supplement
