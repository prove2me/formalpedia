-- Prove2me | Theorems.hex_9d.hex_57.Thm_Formalism_L2_DIV_sum_zmod_sub_const
-- name    : Formalism.L2.DIV.sum_zmod_sub_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:43.571774+00:00
-- url     : https://prove2.me/theorems/9d57e2a9-577f-5479-907d-8360c2aa3bd7
-- title:
--   DIV: sum zmod sub const
-- statement:
--   The DIV construction uses the sum zmod sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L15-L16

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

theorem Formalism.L2.DIV.sum_zmod_sub_const (x : ZMod d → ℝ) (c : ZMod d) : ∑ s, x (s - c) = ∑ s, x s := by sorry
