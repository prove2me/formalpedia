-- Prove2me | Theorems.hex_5a.hex_8e.Thm_TCS7167PackedSubsetSum_candidate_eq
-- name    : TCS7167PackedSubsetSum.candidate_eq
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:22:09.841944+00:00
-- url     : https://prove2.me/theorems/5a8e6bcd-5c0a-5822-babb-17ce1de24467
-- title:
--   Bit-level formula for the planted subset-sum candidate
-- statement:
--   This is an explicit bit-level formula for the planted modular subset-sum candidate `candidate` of definition `TCS7167_PlantedSubsetSum`. That definition builds the function from type equivalences; this theorem writes it with list operations and sums.
--
--   Let $w=(w_0,\dots,w_{N-1})\in\{0,1\}^N$, let $k=k(N)$ be the level of $N$, and put $n=k^2$ and $m=k^2+k$. Read bits as $0/1$, with $w_p=0$ for $p\ge N$. Then
--
--   $$
--   T=\sum_{i<n} w_i\sum_{j<m} w_{\,n+m i+j}\,2^{j},
--   $$
--
--   $$
--   \mathrm{candidate}(w)=1^{N}\,0\;\big\|\;(w_n,\dots,w_{n+nm-1})\;\big\|\;\big(\mathrm{bit}_0(T),\dots,\mathrm{bit}_{m-1}(T)\big).
--   $$
--
--   Here $\mathrm{bit}_j(T)$ is bit $j$ of $T$, least significant first. In words, the first $n$ input bits are the selectors $x_i$, and the next $nm$ bits are the weights $a_i=\sum_{j<m}w_{n+mi+j}2^j$ in little-endian blocks. The padding is discarded. The output is the unary length tag $1^N0$, the weight bits copied verbatim, and the $m$ low-order bits of $\sum_i x_i a_i$, that is, the target modulo $2^m$.
--
--   This formula is the specification needed to prove `TCS7167PackedSubsetSum.candidate_fp`, the polynomial-time computability of the candidate. With it, a Turing-machine construction only has to match concrete list and arithmetic operations, not a composite of equivalences.
--
--   **Formalization Note** `items k` is $k^2$, `width k` is $k^2+k$ and `level N` is the largest $k\le N$ with $k^2+k^2(k^2+k)\le N$, all from the definition file. The bits are `List.getD w p false`, viewed in $\mathbb N$ with `Bool.toNat`. The output bits use `Nat.testBit`.
-- source:
--   Specification of definition TCS7167_PlantedSubsetSum (candidate), which follows R. Impagliazzo and M. Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, §1.1, Definition 1.1, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=4

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
import Mathlib.Algebra.BigOperators.Fin
open Atlas500.B TCS7167PackedSubsetSum

theorem TCS7167PackedSubsetSum.candidate_eq (w : Word) :
    candidate w =
      let n := items (level w.length)
      let m := width (level w.length)
      let T := ∑ i ∈ Finset.range n, (w.getD i false).toNat *
        ∑ j ∈ Finset.range m, (w.getD (n + m*i + j) false).toNat * 2^j
      List.replicate w.length true ++
        false :: ((w.drop n).take (n*m) ++ List.ofFn (fun j : Fin m => T.testBit j)) := by sorry
