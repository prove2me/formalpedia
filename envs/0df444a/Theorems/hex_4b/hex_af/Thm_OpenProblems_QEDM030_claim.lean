-- Prove2me | Theorems.hex_4b.hex_af.Thm_OpenProblems_QEDM030_claim
-- name    : OpenProblems.QEDM030.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:05:44.773069+00:00
-- url     : https://prove2.me/theorems/4baff163-5d21-59cc-ae0f-8b3f1ef58bb4
-- title:
--   All-Edges Sparse Triangle below m^{4/3} on balanced instances
-- statement:
--   Model: word-RAM with Θ(log N)-bit words. Is there a fixed ε > 0 such that for all constants α, δ > 0 there is a randomized (success ≥ 2/3) algorithm that, given a tripartite graph on parts A, B, C with |A|=|B|=|C|=N, m ≥ α N^{3/2} edges and maximum degree ≤ δ√N, decides for every edge whether it lies in a triangle in time O(m^{4/3-ε})? (The conditional-hardness alternative is a separate question.)
-- source:
--   QED open problem QED-M030, https://floration.github.io/QED/#QED-M030

import Mathlib
import Definitions.hex_77.hex_de.Def_QED_M030

namespace OpenProblems.QEDM030
theorem claim : Claim := by sorry
end OpenProblems.QEDM030
