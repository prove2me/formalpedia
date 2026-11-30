-- Prove2me | Theorems.hex_a5.hex_dd.Thm_OpenProblems_QEDE086_claim
-- name    : OpenProblems.QEDE086.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:09.69279+00:00
-- url     : https://prove2.me/theorems/a5ddbab5-285e-4a42-ab69-b4972709ad44
-- title:
--   Matching lower bound for OMv on low-VC-dimension matrices
-- statement:
--   Assume the OMv conjecture (no randomized word-RAM algorithm solves OMv in total time O(n^{3-ε}) for any ε > 0). Prove there are c > 0 and D(n) → ∞ such that for every d(n) with 1 ≤ d(n) ≤ D(n), every ε > 0 and every p, no randomized algorithm with O(n^p) preprocessing answers the n online Boolean matrix-vector queries for n×n matrices of VC-dimension ≤ d(n) in total query time O(n^{3-c/d(n)-ε}) (amortized n^{2-c/d(n)-ε} per query). (Positive alternative is a separate question.)
-- source:
--   QED open problem QED-E086, https://floration.github.io/QED/#QED-E086

import Mathlib
import Definitions.hex_f0.hex_5b.Def_QED_E086

namespace OpenProblems.QEDE086
theorem claim : Claim := by sorry
end OpenProblems.QEDE086
