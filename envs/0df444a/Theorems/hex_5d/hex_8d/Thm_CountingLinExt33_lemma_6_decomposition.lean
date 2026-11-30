-- Prove2me | Theorems.hex_5d.hex_8d.Thm_CountingLinExt33_lemma_6_decomposition
-- name    : CountingLinExt33.lemma_6_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:23:00.83636+00:00
-- url     : https://prove2.me/theorems/5d8d8bb3-bcbd-45bf-af52-3ae461429022
-- title:
--   Lemma 6 — every graph has a partition $V=B\sqcup R\sqcup C$ with $R=N_G(B)$, $|B|\ge5|R|$ and a star map on $C$ (existence)
-- statement:
--   The vertex set of any undirected simple graph $G=(V,E)$ can be partitioned into $B,R,C$ such that:
--
--   1. $B$ is an independent set, $R=N_G(B)$, and $|B|\ge 5|R|$;
--   2. there is a map $f:C\to C$ such that $vf(v)\in E$ and $f(v)\neq v$ for all $v\in C$, and $|f^{-1}(u)|\le 5$ for all $u\in C$.
--
--   **Formalization Note** This is the existence part of Lemma 6; the polynomial-time claim is the milestone "Lemma 6".
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 6, p. 7 (the partition, without the running time)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem lemma_6_decomposition (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n), IsFlowDecomposition G B R C f := by sorry

end CountingLinExt33
