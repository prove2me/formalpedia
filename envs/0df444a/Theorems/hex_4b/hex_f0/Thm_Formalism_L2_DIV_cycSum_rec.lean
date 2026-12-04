-- Prove2me | Theorems.hex_4b.hex_f0.Thm_Formalism_L2_DIV_cycSum_rec
-- name    : Formalism.L2.DIV.cycSum_rec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:13:49.930065+00:00
-- url     : https://prove2.me/theorems/4bf0ca26-dd4f-59ff-8ff0-63dd16471f3a
-- title:
--   DIV: cyc Sum rec
-- statement:
--   The DIV construction uses the cyc Sum rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L84-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L84-L109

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

theorem Formalism.L2.DIV.cycSum_rec (hl : 2 ≤ l) (n : ℕ) (s : ZMod d) :
    (l : ℝ) * cycSum l d Ds n s + cycSum l d Ds n (s - 1) =
      Ds s - (-1 : ℝ) ^ n * ((l : ℝ)⁻¹) ^ n * Ds (s - (n : ZMod d)) := by sorry
