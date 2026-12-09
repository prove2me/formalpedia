-- Prove2me | Theorems.hex_da.hex_eb.Thm_DynApproxIdx_Main_restricted_index_exists
-- name    : DynApproxIdx.Main.restricted_index_exists
-- status  : Open
-- author  : @jonas
-- created : 2026-12-09T11:53:45.408587+00:00
-- url     : https://prove2.me/theorems/daeba414-9fab-5195-8a99-f322f538bbdf
-- title:
--   A fixed-scale dynamic approximate text index with one high-probability guarantee for its lifetime
-- statement:
--   There are constants $c>1$ and $e\in\mathbb N$ such that for each $b>0$ one word-RAM program works for every error budget $k\ge1$ and every advance scale $s\ge2^k$. Its $s$-restricted workload starts with $s$ insertions (or a prefix of them) and contains at most $4s$ operations; after the initial insertions $s/2\le\max(|T|,2^k)\le3s$. A sufficiently large constant multiple of the logarithm of the scale, largest text size and largest input word suffices for the word width.
--
--   With $F=c^k(\log_2 s)^k/k!$, preprocessing costs $O(s)$, updates cost $\tilde O(F)$, and one-occurrence queries cost $\tilde O(m+F)$. For reporting all occurrences add $\mathrm{occ}$ for Hamming distance or $3^k\mathrm{occ}$ for edit distance inside the last bound. The common space bound is $\tilde O(sF)$. The failure estimate is simultaneous over the fixed workload:
--   $$\Pr[\text{some operation exceeds its budget}]\le s^{-b}.$$
--   Every completed answer is correct on every tape. Space is bounded even during recovery, and each finite workload completes almost surely.
--
--   This is the bounded-lifetime construction used as input to the background-rebuilding argument. Section 9 maintains anchors in the parsed text and queries their associated pairs through the errata index; Appendix B controls the dynamic-string calls over one lifetime.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Definition 3.3, Lemma 3.5 and §3.2, pp. 14–16; §9, pp. 46–48 (PDF 48–50); Appendix B, pp. 57–58.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main

theorem restricted_index_exists :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ b : ℝ, 0 < b →
      ∃ (R : DynBrooks.Program) (K : ℝ) (d : ℕ), RestrictedIndex c e b R K d := by sorry

end DynApproxIdx.Main
