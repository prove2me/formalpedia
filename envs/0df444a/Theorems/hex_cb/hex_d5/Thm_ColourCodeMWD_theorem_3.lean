-- Prove2me | Theorems.hex_cb.hex_d5.Thm_ColourCodeMWD_theorem_3
-- name    : ColourCodeMWD.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:41.167656+00:00
-- url     : https://prove2.me/theorems/cbd5cb4e-af2d-5819-871a-e31b611f1ab3
-- title:
--   Theorem 3 — deciding whether the minimum weight decoding flips the logical is NP-hard
-- statement:
--   Given a syndrome of a triangular hexagonal colour code of odd distance $2k+1$ (any $k$; the code `colorCodeZ k` and the syndrome are the input), deciding whether the minimum weight decoding flips the logical — whether the minimum number of errors generating the syndrome is odd, the logical being the mod-2 sum over all data qubits — is NP-hard: `NPOracleHard` of the one-bit task whose only accepted answer is `[true]` if a (equivalently every) minimum-weight error has odd weight and `[false]` otherwise (also for syndromes that no error generates).
--
--   Differences from the source:
--   - generalization: NP-hard: can be used to solve any problem in NP with at most a polynomial increase in time (p. 2) → NPOracleHard: one oracle query between polynomial-time TM2 pre- and postprocessing; the postprocessing may negate the bit; reason: a one-query reduction is a special Turing reduction; the proof (p. 11) decides 3-SAT from the parity bit, whose meaning depends on the parity of |S|
--   - reading: whether the minimum weight decoding flips the logical → whether some minimum-weight error has odd weight (all minimisers have equal weight); false for a syndrome no error generates; reason: p. 2: the Z-logical is the mod-2 sum over all data qubits and is flipped iff an odd number of X-errors occurred
--   - reading: a syndrome for the colour code → an order k (distance 2k+1, every k) and a syndrome of the triangular code colorCodeZ k; reason: the proof uses a weight-d logical with d odd and the red, green and blue boundaries (p. 10), which the triangular codes have
--   - encoding: X-errors, Z-checks, Z-logical → colorCodeZ's Z-errors, X-checks; the X-logical on all qubits; reason: renaming X ↔ Z; same instances
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Theorem 3, p. 2

import Mathlib
import Definitions.hex_11.hex_7e.Def_ColourCodeMWD_Tasks

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-- Walters–Turner, arXiv:2603.04234v1, Theorem 3, p. 2. Given a syndrome of the triangular
hexagonal colour code (of any odd distance), deciding whether the minimum weight decoding
flips the logical — whether the minimum number of errors generating the syndrome is odd —
is NP-hard. -/
theorem theorem_3 : NPOracleHard logicalFlipTask := by sorry

end ColourCodeMWD
