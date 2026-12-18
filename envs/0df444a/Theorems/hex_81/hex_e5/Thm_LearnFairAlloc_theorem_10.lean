-- Prove2me | Theorems.hex_81.hex_e5.Thm_LearnFairAlloc_theorem_10
-- name    : LearnFairAlloc.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:34.701858+00:00
-- url     : https://prove2.me/theorems/81e5c5ff-ca22-505d-8db4-b3263fed5826
-- title:
--   Theorem 10 — Forbidden-Tuple Elimination is NP-complete, also for interval blacklists and contiguous allocations
-- statement:
--   Forbidden-Tuple Elimination asks, for given $n$, $m$ and a blacklist of tuples $(i,B,B')$ with $B\cap B'=\emptyset$, whether some almost-contiguous allocation $A$ satisfies, for every tuple, $A_i\neq B$ or $A_j\neq B'$ for all $j\neq i$. This problem is NP-complete. It remains NP-complete when every bundle occurring in a tuple is an interval and the sought allocation is required to be contiguous. NP-complete means in NP and NP-hard under polynomial-time many-one reductions (published `CookPvsNP` classes). Inputs are coded with $n$ and $m$ in unary and the blacklist as an explicit list of tuples.
--
--   Differences from the source:
--   - reading: the input encoding is unspecified → $n$ and $m$ in unary, and the blacklist as an explicit list of tuples, each an agent index in unary and two characteristic strings of length $m$, over a three-letter alphabet; strings that are not codes of valid inputs are outside the language; reason: with $m$ in binary the witness allocation would be exponentially long, while the paper's membership proof uses the allocation itself as the witness.
--   - encoding: "NP-complete" → `CookPvsNP.NPComplete`: in NP, and every NP language over a finite nonempty alphabet reduces by a polynomial-time many-one reduction (one-tape Turing machines); reason: the published machine model.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 10, p. 39 (PDF 40)

import Mathlib
import Definitions.hex_b2.hex_99.Def_LearnFairAlloc_Complexity

namespace LearnFairAlloc

/-- Theorem 10 (arXiv:2606.31457v3, p. 39, PDF 40): Forbidden-Tuple Elimination (existence of an
almost-contiguous allocation consistent with a given blacklist) is NP-complete, and it remains
NP-complete when every bundle in a blacklist tuple is an interval and the sought allocation is
contiguous. -/
theorem theorem_10 :
    CookPvsNP.NPComplete FTELang ∧ CookPvsNP.NPComplete FTEIntervalLang := by sorry

end LearnFairAlloc
