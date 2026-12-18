-- Prove2me | Theorems.hex_ce.hex_66.Thm_LearnFairAlloc_fteInterval_mem_NP
-- name    : LearnFairAlloc.fteInterval_mem_NP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:30:07.196546+00:00
-- url     : https://prove2.me/theorems/ce66d0b7-4224-5eea-8af5-58eacd418c9c
-- title:
--   Interval Forbidden-Tuple Elimination is in NP
-- statement:
--   The restricted variant of Forbidden-Tuple Elimination admits only blacklists $\mathcal B$ in which every bundle $B,B'$ of every tuple $(i,B,B')$ is an interval of consecutive items, and asks whether there is a **contiguous** allocation $A=(A_1,\dots,A_n)$ of the items $1,\dots,m$ (every bundle an interval, possibly empty) such that for every $(i,B,B')\in\mathcal B$,
--
--   $$A_i\neq B\quad\text{or}\quad A_j\neq B'\ \text{for all } j\neq i.$$
--
--   With the same string encoding as the unrestricted problem (strings that are not codes of valid restricted inputs are outside the language), this language belongs to Cook's class $\mathrm{NP}$.
--
--   This is the membership half of the second sentence of Theorem 10.
-- source:
--   Liu, Kempe, Micha, Learning Fair Allocation of Indivisible Items from Limited Feedback, arXiv:2606.31457v3, p. 39 (PDF 40), Theorem 10 (second sentence) and its proof

import Mathlib
import Definitions.hex_b2.hex_99.Def_LearnFairAlloc_Complexity

namespace LearnFairAlloc

/-- Membership half of Theorem 10, restricted variant (arXiv:2606.31457v3, p. 39, PDF 40): the
interval-blacklist / contiguous-allocation variant of Forbidden-Tuple Elimination is in NP. -/
theorem fteInterval_mem_NP : FTEIntervalLang ∈ CookPvsNP.NP FTSym := by sorry

end LearnFairAlloc
