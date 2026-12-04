-- Prove2me | Theorems.hex_8e.hex_83.Thm_SingleInteraction_hSIH_entriesPolyTime
-- name    : SingleInteraction.hSIH_entriesPolyTime
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T15:41:08.82968+00:00
-- url     : https://prove2.me/theorems/8e83ab6f-e6b7-52cc-895e-0a693245a694
-- title:
--   Theorem 60, second clause — the entries of $h=Z\otimes Z+X\otimes Y-Y\otimes X$ are polynomial-time computable
-- statement:
--   Let $h=Z\otimes Z+X\otimes Y-Y\otimes X$ be the fixed two-qubit interaction of eq. (30) of the paper.
--
--   **Statement.** The entries of $h$ are polynomial-time computable in the sense of Definition 31: there is a deterministic algorithm which, given a precision parameter $q$ and a pair of basis states $(s,t)$, outputs a rational approximation $r+r'i$ with
--
--   $$
--   \big|\,r+r'i-h_{s,t}\,\big|\le2^{-q}
--   $$
--
--   in time polynomial in $q$.
--
--   This is the second clause of Theorem 60 (the admissibility condition on the interaction in the definition of the problem $\mathrm{SIH}_2$). For this $h$ the entries are Gaussian integers, so the algorithm can output them exactly; the content of the statement is the construction of the machine. It is stated on its own so that it can be registered separately from membership in QMA and QMA-hardness.
--
--   **Formalization Note.** Computation is Mathlib's `Turing.TM2ComputableInPolyTime`; $q$ is given in unary, the basis states as lists of bits, and the output as a pair of binary rationals with positive denominators (definition `SingleInteraction_EntriesPolyTime`).
-- source:
--   Hecker, The Complexity of Single-Interaction Hamiltonians, arXiv:2609.39592 (held version, sha256 19ddc444…), §5.1, p.55, Theorem 60 and eq. (30); Definition 31, p.29

import Mathlib
import Definitions.hex_16.hex_5a.Def_SingleInteraction_hSIH
import Definitions.hex_48.hex_8e.Def_SingleInteraction_EntriesPolyTime

namespace SingleInteraction

/-- Second clause of Theorem 60 (Hecker, *The Complexity of Single-Interaction Hamiltonians*,
arXiv:2609.39592 (held version, sha256 19ddc444…), §5.1, p.55, eq. (30), with Definition 31,
p.29): the entries of the fixed interaction `h = Z ⊗ Z + X ⊗ Y − Y ⊗ X` are polynomial-time
computable. -/
theorem hSIH_entriesPolyTime : EntriesPolyTime hSIH := by sorry

end SingleInteraction
