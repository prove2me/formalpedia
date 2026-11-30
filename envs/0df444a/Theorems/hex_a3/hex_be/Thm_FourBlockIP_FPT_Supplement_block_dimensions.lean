-- Prove2me | Theorems.hex_a3.hex_be.Thm_FourBlockIP_FPT_Supplement_block_dimensions
-- name    : FourBlockIP.FPT.Supplement.block_dimensions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:11.077734+00:00
-- url     : https://prove2.me/theorems/a3be0551-ad40-45c1-b65e-2d021c7db058
-- title:
--   Block dimensions $t=k2^{k-1}+k$ and $s=2^k+k$ of the fair-matching 4-block IP (Koutecký–Lassota–Ligthart, Appendix B)
-- statement:
--   Let $V$ be a set of $k$ vertices. The local variables of one colour block of the integer program (15)–(17) are the $a_{c,T,v}$ for pairs $(T,v)$ with $v\in T\subseteq V$, together with the $k$ variables $\sigma_{c,v}$, $v\in V$. The local constraints are the constraints (16), one for every $T\subseteq V$, and the $k$ constraints (17). The block dimensions are therefore
--
--   $$t=\#\{(T,v):v\in T\subseteq V\}+k=k\,2^{k-1}+k,\qquad s=\#\{T:T\subseteq V\}+k=2^k+k .$$
--
--   These counts enter the running time of Theorem 13: both block dimensions are bounded by a function of $k=|V|$ alone, which is what makes Theorem 2 applicable with parameter $k$.
--
--   **Formalization Note** $V=\mathrm{Fin}\,k$; the first identity counts the pairs $(T,v)\in2^V\times V$ with $v\in T$, the second counts all subsets of $V$; both are stated with the $+k$ of the source. For $k=0$ the first count is $0=0\cdot2^{0}$ in natural-number arithmetic.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Appendix B, p. 20: 'The local variables of block c are the a_{c,T,v} for v ∈ T and the σ_{c,v}, so t = k2^{k−1} + k. The global constraints are (15), so r = k, and the local constraints of block c are (16) and (17), so s = 2^k + k.'

import Mathlib

namespace FourBlockIP.FPT.Supplement

open Finset

theorem block_dimensions (k : ℕ) :
    ((univ : Finset (Finset (Fin k) × Fin k)).filter (fun Tv => Tv.2 ∈ Tv.1)).card + k =
        k * 2 ^ (k - 1) + k ∧
      (univ : Finset (Finset (Fin k))).card + k = 2 ^ k + k := by sorry

end FourBlockIP.FPT.Supplement
