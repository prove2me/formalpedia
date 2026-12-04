-- Prove2me | Theorems.hex_5e.hex_ba.Thm_GlobalTheory_T_continuity_baseChange_affine_cofiltered_limit
-- name    : GlobalTheory.T.continuity_baseChange_affine_cofiltered_limit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:30.022659+00:00
-- url     : https://prove2.me/theorems/5eba83a2-9596-5ddb-b23f-dcec2c4e76a9
-- title:
--   T: continuity base Change affine cofiltered limit
-- statement:
--   The T construction uses the continuity base Change affine cofiltered limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuityBaseChangeAffineCofilteredLimitStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuityBaseChangeAffineCofilteredLimitStatement.lean#L7-L11

import Mathlib
import Definitions.hex_75.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimit
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_81.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimitStatement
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

theorem GlobalTheory.T.continuity_baseChange_affine_cofiltered_limit : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (S : Scheme.{0}) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), IsLimit c → (∀ i, IsAffineHom (G.obj i).hom) → ∀ (W : Scheme.{0}) (r : W ⟶ S), IsAffine W → ContCone R F ((bc (sch.map r)).mapCone c) := by sorry
