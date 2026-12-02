-- Prove2me | Theorems.hex_9b.hex_6f.Thm_GlobalTheory_T_exists_simplicialCochain_representing_class_acyclicLevels
-- name    : GlobalTheory.T.exists_simplicialCochain_representing_class_acyclicLevels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:14.31754+00:00
-- url     : https://prove2.me/theorems/9b6feb18-f38e-52c5-86c8-94ec3903c8b3
-- title:
--   T: exists simplicial Cochain representing class acyclic Levels
-- statement:
--   The T construction uses the exists simplicial Cochain representing class acyclic Levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicLStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimplicialCochainRepresentingClassAcyclicLStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicL
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_d9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicLStatement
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

theorem GlobalTheory.T.exists_simplicialCochain_representing_class_acyclicLevels : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (n : ℕ), (∀ k m : ℕ, 0 < m → k + m = n → ∀ y : H R (disc.obj (E.obj (op (SimplexCategory.mk (k))))) F m, y = 0) → ∀ x : H R E F n, ∃ s : (free R).obj (E.obj (op (SimplexCategory.mk (n)))) ⟶ F, cobd s = 0 ∧ IsCls s x := by sorry
