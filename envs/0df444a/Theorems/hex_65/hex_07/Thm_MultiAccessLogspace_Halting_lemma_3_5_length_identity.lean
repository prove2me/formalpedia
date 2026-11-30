-- Prove2me | Theorems.hex_65.hex_07.Thm_MultiAccessLogspace_Halting_lemma_3_5_length_identity
-- name    : MultiAccessLogspace.Halting.lemma_3_5_length_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:10.626851+00:00
-- url     : https://prove2.me/theorems/6507d6cb-64a9-4eb0-b309-dba0975c4790
-- title:
--   $b-1+b\,(b^{d-1}-1)=b^d-1$
-- statement:
--   This is the identity closing the induction in the proof of Lemma 3.5 (hyporuler length bound). For natural numbers $b\ge1$ and $d\ge1$,
--
--   $$
--   b-1+b\cdot\bigl(b^{d-1}-1\bigr)=b^{d}-1 .
--   $$
--
--   A $(d,b)$-hyporuler consists of at most $b-1$ copies of the value $d$ and at most $b$ blocks that are $(d-1,b)$-hyporulers, each of length at most $b^{d-1}-1$ by induction. Its length is therefore at most $b^d-1$.
--
--   **Formalization Note** Natural-number subtraction is truncated; the hypotheses $b\ge1$, $d\ge1$ make every subtraction exact.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3.1, proof of Lemma 3.5 (PDF p. 7): "N ≤ b − 1 + b·(b^{d−1} − 1) = b^d − 1"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_3_5_length_identity (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    b - 1 + b * (b ^ (d - 1) - 1) = b ^ d - 1 := by sorry

end MultiAccessLogspace.Halting
