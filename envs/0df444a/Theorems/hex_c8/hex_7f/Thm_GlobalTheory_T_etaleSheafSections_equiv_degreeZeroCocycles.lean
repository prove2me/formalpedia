-- Prove2me | Theorems.hex_c8.hex_7f.Thm_GlobalTheory_T_etaleSheafSections_equiv_degreeZeroCocycles
-- name    : GlobalTheory.T.etaleSheafSections_equiv_degreeZeroCocycles
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:03.043506+00:00
-- url     : https://prove2.me/theorems/c87f5a06-b3f7-54b4-aca7-657e856c2f6d
-- title:
--   T: etale Sheaf Sections equiv degree Zero Cocycles
-- statement:
--   The T construction uses the etale Sheaf Sections equiv degree Zero Cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsEquivDegreeZeroCocyclesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsEquivDegreeZeroCocyclesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsEquivDegreeZeroCocycles
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsEquivDegreeZeroCocyclesStatement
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

theorem GlobalTheory.T.etaleSheafSections_equiv_degreeZeroCocycles : ∀ (R : Type) [CommRing R] (F : Shv R), ∃ ι : F.obj ⋙ forget₂ _ AddCommGrpCat.{1} ⟶ sch.op ⋙ HC R F ⋙ HomologicalComplex.eval _ _ 0, ∀ U : Scheme.{0}ᵒᵖ, Function.Injective (ι.app U) ∧ ∀ z : ((HC R F).obj (op (sch.obj U.unop))).X 0, ((HC R F).obj (op (sch.obj U.unop))).d 0 (0 + 1) z = 0 ↔ ∃ x, ι.app U x = z := by sorry
