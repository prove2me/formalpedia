-- Prove2me | Theorems.hex_8b.hex_4f.Thm_OpenProblems_QEDM016_claim
-- name    : OpenProblems.QEDM016.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:17:11.663289+00:00
-- url     : https://prove2.me/theorems/8b4f024a-3a74-4870-9c8b-2689d094cdf6
-- title:
--   Additive excess for sorting pattern-avoiding sequences
-- statement:
--   For a permutation τ let C_τ(n) be the minimum worst-case number of comparisons of a decision tree (knowing τ) that sorts a_1,…,a_n under the promise that their order pattern lies in Av_n(τ), and δ_τ = limsup_n (C_τ(n) − log_2|Av_n(τ)|)/n ∈ [0,2]. Prove or disprove: δ_τ = 0 for every permutation τ.
-- source:
--   QED open problem QED-M016, https://floration.github.io/QED/#QED-M016

import Mathlib
import Definitions.hex_89.hex_c9.Def_QED_M016

namespace OpenProblems.QEDM016
theorem claim : Claim := by sorry
end OpenProblems.QEDM016
