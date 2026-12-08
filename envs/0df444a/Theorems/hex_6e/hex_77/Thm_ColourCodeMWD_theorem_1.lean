-- Prove2me | Theorems.hex_6e.hex_77.Thm_ColourCodeMWD_theorem_1
-- name    : ColourCodeMWD.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:41.088472+00:00
-- url     : https://prove2.me/theorems/6e777727-2437-538f-9d61-d39afa610965
-- title:
--   Theorem 1 — minimum weight decoding of the colour code is NP-hard, in the infinite lattice and in the triangular codes
-- statement:
--   In the colour code (code-capacity X-noise, all errors equally likely), the problem of finding a minimum weight decoding for a given syndrome is NP-hard:
--
--   (a) in the boundary-free (infinite) hexagonal colour code, a syndrome being a finite set of nodes given with signed unary coordinates, and an accepted answer being any minimum weight decoding (or the report that no error-set generates the syndrome);
--
--   (b) in the triangular hexagonal colour codes of every odd distance $2k+1$ (the published task `decodingSearchTask .colorCodeZ`).
--
--   NP-hard means `NPOracleHard`: for every NP language there are polynomial-time (TM2) preprocessing and postprocessing maps such that one query to the task, answered by any accepted answer, decides membership. Conjunct (b) is the first conjunct of the published theorem `QECDecodingHardness.AllThree.np_hard_all_three_decoding_problems` (Gu–Wang–Kubica).
--
--   Differences from the source:
--   - generalization: NP-hard: can be used to solve any problem in NP with at most a polynomial increase in time (a polynomial-time Turing reduction, p. 2) → NPOracleHard: one oracle query between polynomial-time TM2 pre- and postprocessing, correct for every accepted answer; reason: a one-query reduction is a special Turing reduction, so the Lean claim implies the paper's; p. 2 derives Theorem 1 from Lemma 2 by one call
--   - reading: NP-hardness with respect to the diameter D of the syndrome → bulk syndromes encoded node by node with signed unary coordinates; hardness in the encoding length; reason: after a translation the unary encoding has length polynomial in D (|S| = O(D²), p. 2)
--   - reading: in the colour code (the infinite lattice, or a large finite lattice, p. 2) → both: (a) the infinite lattice ℤ² and (b) the triangular codes colorCodeZ k of every order k; reason: the paper claims both settings; the triangular family is its standard finite code (Figure 1a, p. 3)
--   - encoding: finding a minimum weight decoding for a given syndrome → search relation: [false] iff no error-set generates the syndrome, else true followed by any minimum weight decoding; every minimiser accepted; reason: infeasible syndromes get an explicit answer instead of a fictitious one; same problem on feasible inputs
--   - encoding: X-errors and Z-checks → colorCodeZ's Z-errors and X-checks on the same triangle/vertex incidence (conjunct b); reason: renaming X ↔ Z; same instances
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_11.hex_7e.Def_ColourCodeMWD_Tasks

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-- Walters–Turner, arXiv:2603.04234v1, Theorem 1, p. 2. Finding a minimum weight decoding of
a given syndrome is NP-hard (a) in the boundary-free (infinite) hexagonal colour code, with
the syndrome given by unary node coordinates, and (b) in the triangular hexagonal colour
codes of every odd distance (the published `decodingSearchTask .colorCodeZ`). -/
theorem theorem_1 :
    NPOracleHard bulkSearchTask ∧ NPOracleHard (decodingSearchTask .colorCodeZ) := by sorry

end ColourCodeMWD
