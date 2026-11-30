-- Prove2me | Theorems.hex_8f.hex_ee.Thm_Hs_le_log_d
-- name    : Hs_le_log_d
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:44:44.22268+00:00
-- url     : https://prove2.me/theorems/8fee2077-54f3-48c9-ae4e-9e1deeae65c2
-- title:
--   Shannon entropy is bounded by the logarithm of the alphabet size
-- statement:
--   Let $A$ be a finite set, and let $p$ be a probability distribution on $A$ with Shannon entropy $H(p)=-\sum_{a\in A} p(a)\log p(a)$, using the natural logarithm and the convention $0\log0=0$. Then
--   $$H(p)\le\log |A|.$$
--
--   The bound depends only on the number of available outcomes.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ClassicalInfo/Entropy.lean#L107-L125

import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_67.hex_2a.Def_QuantumInfo_ClassicalInfo_Entropy
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Shannon entropy

Definitions and facts about the Shannon entropy function -x*ln(x), both on a single
variable and on a distribution.

There is significant overlap with `Real.negMulLog` and `Real.binEntropy` in Mathlib,
and probably these files could be combined in some form. -/

open NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

theorem Hs_le_log_d (d : ProbDistribution α) : Hₛ d ≤ Real.log (Fintype.card α) := by sorry
