-- Prove2me | Theorems.hex_b3.hex_35.Thm_Formalism_L2_DIV_gamma_sub
-- name    : Formalism.L2.DIV.gamma_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:52:55.131872+00:00
-- url     : https://prove2.me/theorems/b33514ac-b878-5e05-9868-e4e9dd205311
-- title:
--   DIV: gamma sub
-- statement:
--   The DIV construction uses the gamma sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L50-L58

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

theorem Formalism.L2.DIV.gamma_sub (hl : 2 ≤ l) (S : ℝ) :
    (l : ℝ) / ((l : ℝ) ^ 2 - 1) * S - S / ((l : ℝ) + 1) = S / ((l : ℝ) ^ 2 - 1) := by sorry
