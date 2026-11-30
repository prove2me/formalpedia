-- Prove2me | Theorems.hex_7b.hex_22.Thm_Formalism_DivisionValues_second_complement_parameter_bounds
-- name    : Formalism.DivisionValues.second_complement_parameter_bounds
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:24:05.38752+00:00
-- url     : https://prove2.me/theorems/7b22d3de-5a05-400f-83b5-850debd275b9
-- title:
--   Division Values: second complement parameter bounds
-- statement:
--   The Division Values construction uses the second complement parameter bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/SecondComplementParameterBounds.lean#L398-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/SecondComplementParameterBounds.lean#L398-L410

import Mathlib
import Definitions.hex_2a.hex_4a.Def_Formalism_QuotientMetricDivisors_Complement2Normaliser
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
noncomputable section
open Formalism Formalism.DivisionValues
open PlaceSumConjugation

theorem Formalism.DivisionValues.second_complement_parameter_bounds (f m b L B0 : ℝ) (hB0 : B0 = f * m * b * L) (hf : 1 ≤ f) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hb : 0 ≤ b) : 0 ≤ f * b ∧ f * b * L ≤ B0 ∧ b ≤ B0 := by sorry
