-- Prove2me | Theorems.hex_51.hex_39.Thm_RecoveryStorage3SUM_Tradeoff_marked_iff_witness
-- name    : RecoveryStorage3SUM.Tradeoff.marked_iff_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:33:45.401039+00:00
-- url     : https://prove2.me/theorems/51392eb4-8d3e-5d1c-8008-61778f21ac42
-- title:
--   Lemma 4.1: $c\in R+B$ iff $R$ contains a witness of $c$
-- statement:
--   Marking criterion in the proof of Lemma 4.1 (heavy coverage), p.10.
--
--   Let $A,B\subseteq\mathbb Z$ be finite and let $R\subseteq A$ be the random sample drawn in preprocessing. The marked set is $C^\star=R+B$. For a value $c$, call $a\in A$ a *witness* of $c$ if $c-a\in B$; there are $\mathrm{count}(c)$ witnesses. Then
--
--   $$c\in R+B\iff R\cap\{a\in A:\ c-a\in B\}\ne\emptyset,$$
--
--   that is, $c$ is marked if and only if $R$ contains at least one of its witnesses. This is why a heavy value, which has at least $n^{\delta}\log^2 n$ witnesses, is unmarked only with probability $(1-\mathrm{count}(c)/n)^{|R|}\le n^{-3\log n}$.
--
--   **Formalization Note** $R+B$ is the pointwise sumset of finite sets of integers.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 (c is marked iff R contains a witness), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open Pointwise

/-- Proof of Lemma 4.1, p.10: for a sample `R ⊆ A`, a value `c` is marked (`c ∈ R + B`) iff `R`
contains at least one of the `count(c)` witnesses `a ∈ A` with `c - a ∈ B`. -/
theorem marked_iff_witness (A B R : Finset ℤ) (hR : R ⊆ A) (c : ℤ) :
    c ∈ R + B ↔ (R ∩ A.filter (fun a => c - a ∈ B)).Nonempty := by sorry

end RecoveryStorage3SUM.Tradeoff
