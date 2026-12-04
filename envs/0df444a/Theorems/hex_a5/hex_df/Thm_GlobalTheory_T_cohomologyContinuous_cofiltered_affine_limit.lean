-- Prove2me | Theorems.hex_a5.hex_df.Thm_GlobalTheory_T_cohomologyContinuous_cofiltered_affine_limit
-- name    : GlobalTheory.T.cohomologyContinuous_cofiltered_affine_limit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:12:48.632439+00:00
-- url     : https://prove2.me/theorems/a5dfc88c-6531-5a47-8b74-e3a9a83d5ed7
-- title:
--   T: cohomology Continuous cofiltered affine limit
-- statement:
--   The T construction uses the cohomology Continuous cofiltered affine limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimitStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimitStatement.lean#L7-L11

import Mathlib
import Definitions.hex_95.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimit
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_54.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cohomologyContinuous_cofiltered_affine_limit : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Scheme.{0}) (c : Cone G), IsLimit c → (∀ i, IsAffine (G.obj i)) → ContCone R F (sch.mapCone c) := by sorry
