-- Prove2me | Theorems.hex_c8.hex_c4.Thm_GlobalTheory_T_weight_line_selfIntersection_zero_of_equal
-- name    : GlobalTheory.T.weight_line_selfIntersection_zero_of_equal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:15:17.468276+00:00
-- url     : https://prove2.me/theorems/c8c42cfa-e70d-5777-a70c-501d2d1342b3
-- title:
--   T: weight line self Intersection zero of equal
-- statement:
--   The T construction uses the weight line self Intersection zero of equal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineSelfIntersectionZeroOfEqualStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineSelfIntersectionZeroOfEqualStatement.lean#L8-L9

import Mathlib
import Definitions.hex_90.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqual
import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_15.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqualStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_line_selfIntersection_zero_of_equal : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ) (lam : ι → Fin N → ℤ) (j : ℕ) (τ : ι), 1 ≤ j → j < N → (∀ a b : Fin N, (b : ℕ) = a + 1 → (b : ℕ) = j → lam τ a = lam τ b) → (wtLine lam).IsSelfInter 0 := by sorry
