-- Prove2me | Theorems.hex_89.hex_4e.Thm_MOLS_exists_ge_102
-- name    : MOLS.exists_ge_102
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T07:23:47.645506+00:00
-- url     : https://prove2.me/theorems/894ee676-c4bd-5a00-9373-b62201bf30f7
-- title:
--   Orthogonal Latin squares at every order at least 102
-- statement:
--   For every natural number $n\ge102$, there exist two orthogonal Latin squares of order $n$. For $n\equiv2\pmod4$, the proof writes $n=4m+x$ with $m$ coprime to six and $x\in\{10,14,18,22\}$, then uses the five-column transversal array and a truncated group. The finite designs for the seed orders are checked in Lean. The other residue classes use linear and product constructions. Alexander Richard Towell directed this work, with substantial OpenAI Codex assistance.
-- source:
--   R. C. Bose, S. S. Shrikhande and E. T. Parker, Further Results on the Construction of Mutually Orthogonal Latin Squares and the Falsity of Euler’s Conjecture, https://doi.org/10.4153/CJM-1960-016-5. Theorem 10, pp. 202–203, specialized to n≥102 using Theorem 8(ii), p. 198, Example (11), pp. 200–201, Theorem 3 and Example (2), p. 193, and Theorem 9, p. 199.

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

theorem MOLS.exists_ge_102 {n : ℕ} (hn : 102 ≤ n) : Nonempty (MOLS n) := by sorry
