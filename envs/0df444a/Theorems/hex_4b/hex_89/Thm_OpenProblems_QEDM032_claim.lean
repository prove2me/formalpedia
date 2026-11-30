-- Prove2me | Theorems.hex_4b.hex_89.Thm_OpenProblems_QEDM032_claim
-- name    : OpenProblems.QEDM032.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:03:54.10418+00:00
-- url     : https://prove2.me/theorems/4b89c75e-9713-56dd-b19c-d5e86ebb436f
-- title:
--   Beyond the D <= N^{0.172} wall for thin matrix products
-- statement:
--   Call ε good if there is γ > 0 such that for every constant K some deterministic word-RAM algorithm, given 1 ≤ D ≤ N^ε, X ∈ ℤ^{N×D}, Y ∈ ℤ^{D×N} with |entries| ≤ N^K and a list of at most N²/√D index pairs, outputs those entries of XY in O(N²/D^γ) time. Let ε* = sup of good ε. Is ε* > ln4/(5 ln5)? (Barrier version (b) is a separate question.)
-- source:
--   QED open problem QED-M032, https://floration.github.io/QED/#QED-M032

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

namespace OpenProblems.QEDM032
theorem claim : Claim := by sorry
end OpenProblems.QEDM032
