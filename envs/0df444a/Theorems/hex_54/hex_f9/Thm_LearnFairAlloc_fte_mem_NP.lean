-- Prove2me | Theorems.hex_54.hex_f9.Thm_LearnFairAlloc_fte_mem_NP
-- name    : LearnFairAlloc.fte_mem_NP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:30:17.512216+00:00
-- url     : https://prove2.me/theorems/54f98caf-1f3c-512f-b664-32737a5617c2
-- title:
--   Forbidden-Tuple Elimination is in NP
-- statement:
--   **Forbidden-Tuple Elimination** asks, given $n$ agents, $m$ items $1,\dots,m$ in a fixed order and a blacklist $\mathcal B$ of tuples $(i,B,B')$ with $i\in[n]$ and disjoint $B,B'\subseteq[m]$, whether there is an almost-contiguous allocation $A=(A_1,\dots,A_n)$ (every bundle is an interval plus at most one further item) that is consistent with $\mathcal B$: for every $(i,B,B')\in\mathcal B$,
--
--   $$A_i\neq B\quad\text{or}\quad A_j\neq B'\ \text{for all } j\neq i.$$
--
--   Inputs are strings over a three-letter alphabet (sizes in unary, each tuple as the agent index in unary followed by the characteristic strings of $B$ and $B'$); strings that are not codes of valid inputs are not in the language.
--
--   The statement: this language belongs to the class $\mathrm{NP}$ in the sense of Cook (one-tape Turing machines; a polynomially bounded certificate together with a polynomial-time checking relation).
--
--   This is the membership half of Theorem 10; the certificate is the allocation itself.
-- source:
--   Liu, Kempe, Micha, Learning Fair Allocation of Indivisible Items from Limited Feedback, arXiv:2606.31457v3, p. 39 (PDF 40), Theorem 10 and its proof ("Membership in NP is obvious, with an allocation A serving as a witness")

import Mathlib
import Definitions.hex_b2.hex_99.Def_LearnFairAlloc_Complexity

namespace LearnFairAlloc

/-- Membership half of Theorem 10 (arXiv:2606.31457v3, p. 39, PDF 40): Forbidden-Tuple Elimination
is in NP (the allocation is a polynomial-size certificate checkable in polynomial time). -/
theorem fte_mem_NP : FTELang ∈ CookPvsNP.NP FTSym := by sorry

end LearnFairAlloc
