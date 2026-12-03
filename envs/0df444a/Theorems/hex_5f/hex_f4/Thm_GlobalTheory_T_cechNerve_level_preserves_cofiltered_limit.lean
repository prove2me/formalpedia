-- Prove2me | Theorems.hex_5f.hex_f4.Thm_GlobalTheory_T_cechNerve_level_preserves_cofiltered_limit
-- name    : GlobalTheory.T.cechNerve_level_preserves_cofiltered_limit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:32.333799+00:00
-- url     : https://prove2.me/theorems/5ff4d034-20ac-5486-a688-5682cc206c45
-- title:
--   T: cech Nerve level preserves cofiltered limit
-- statement:
--   The T construction uses the cech Nerve level preserves cofiltered limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNerveLevelPreservesCofilteredLimitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNerveLevelPreservesCofilteredLimitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimit
import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_b5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimitStatement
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

theorem GlobalTheory.T.cechNerve_level_preserves_cofiltered_limit : ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (A : I ⥤ Arrow PSh) (cA : Cone A), IsLimit (Arrow.leftFunc.mapCone cA) → (∀ ⦃i j : I⦄ (f : i ⟶ j), IsIso (A.map f).right) → (∀ i, IsIso (cA.π.app i).right) → ∀ k : SimplexCategoryᵒᵖ, Nonempty (IsLimit (((evaluation _ PSh).obj k).mapCone (SimplicialObject.cechNerve.mapCone cA))) := by sorry
