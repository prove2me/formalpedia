-- Prove2me | Theorems.hex_5d.hex_0e.Thm_Formalism_L2_DIV_alt_sum_bounds
-- name    : Formalism.L2.DIV.alt_sum_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:14:01.89633+00:00
-- url     : https://prove2.me/theorems/5d0e981c-3e36-5884-9069-359f1d577d36
-- title:
--   DIV: alt sum bounds
-- statement:
--   The DIV construction uses the alt sum bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L66-L79

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ)

theorem Formalism.L2.DIV.alt_sum_bounds : ∀ (n : ℕ) (c : ℕ → ℝ), (∀ k, 0 ≤ c k) → (∀ k, c (k + 1) ≤ c k) →
    0 ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * c k ∧ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * c k ≤ c 0
  := by sorry
