-- Prove2me | Theorems.hex_ce.hex_dc.Thm_GlobalTheory_T_face_map_complex_quasi_iso_iff_epi_exact
-- name    : GlobalTheory.T.face_map_complex_quasi_iso_iff_epi_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:40.778125+00:00
-- url     : https://prove2.me/theorems/cedcc564-0543-5d51-a425-19ecf1efe815
-- title:
--   T: face map complex quasi iso iff epi exact
-- statement:
--   The T construction uses the face map complex quasi iso iff epi exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AugmentedExactIffStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AugmentedExactIffStatement.lean#L7-L8

import Mathlib
import Definitions.hex_65.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedExactIff
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedExactIffStatement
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

theorem GlobalTheory.T.face_map_complex_quasi_iso_iff_epi_exact : ∀ (C : Type 2) [Category.{1} C] [Abelian C] (K : SimplicialObject C) (B : C) (f : K ⟶ (SimplicialObject.const C).obj B), QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex C).map f) ↔ (Epi (f.app (op (SimplexCategory.mk (0)))) ∧ (∃ w : (K.δ (n := 0) 0 - K.δ (n := 0) 1) ≫ f.app (op (SimplexCategory.mk (0))) = 0, (ShortComplex.mk _ _ w).Exact) ∧ ∀ n : ℕ, ((AlgebraicTopology.alternatingFaceMapComplex C).obj K).ExactAt (n + 1)) := by sorry
