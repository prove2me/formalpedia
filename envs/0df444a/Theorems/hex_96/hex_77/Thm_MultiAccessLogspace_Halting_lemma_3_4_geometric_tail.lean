-- Prove2me | Theorems.hex_96.hex_77.Thm_MultiAccessLogspace_Halting_lemma_3_4_geometric_tail
-- name    : MultiAccessLogspace.Halting.lemma_3_4_geometric_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:06.377874+00:00
-- url     : https://prove2.me/theorems/96779cc3-0d44-5265-a63b-e0802baaf484
-- title:
--   $1-\sum_{h=1}^d 2^{-h}=2^{-d}$
-- statement:
--   This is the identity used in the proof of Lemma 3.4 (generating hyporulers). For every $d\in\mathbb N$,
--
--   $$
--   1-\sum_{h=1}^{d}2^{-h}=2^{-d}.
--   $$
--
--   In the source, if $\Pr[H_j=h]=2^{-h}$ for every $h\in[d]$, then $\Pr[H_j\notin[d]]=2^{-d}$. Similarly, $\Pr[H_i\notin[h_j]]=2^{-h_j}=\Pr[H_i=h_j]$, which is the key symmetry in the proof.
--
--   **Formalization Note** The sum ranges over `Finset.Icc 1 d` and the identity is stated over $\mathbb R$; for $d=0$ both sides equal $1$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3.1, proof of Lemma 3.4 (PDF p. 6): "Pr[H_j ∉ [d]] = 1 − Σ_{h=1}^d 2^{−h} = 2^{−d}"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_3_4_geometric_tail (d : ℕ) : 1 - ∑ h ∈ Finset.Icc 1 d, (2 : ℝ)⁻¹ ^ h = (2 : ℝ)⁻¹ ^ d := by sorry

end MultiAccessLogspace.Halting
