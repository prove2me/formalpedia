-- Prove2me | Theorems.hex_5f.hex_c3.Thm_GlobalTheory_T_restrictScalarsMatrixOfBasis_hom_injective_isUnit
-- name    : GlobalTheory.T.restrictScalarsMatrixOfBasis_hom_injective_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:39.251588+00:00
-- url     : https://prove2.me/theorems/5fc3f2b6-06ad-4129-8703-24d4eda4a817
-- title:
--   T: restrict Scalars Matrix Of Basis hom injective is Unit
-- statement:
--   The T construction uses the restrict Scalars Matrix Of Basis hom injective is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnit
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restrictScalarsMatrixOfBasis_hom_injective_isUnit : ∀ (R A β κ : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A), res b (1 : Matrix κ κ A) = 1 ∧ (∀ g h : Matrix κ κ A, res b (g * h) = res b g * res b h) ∧ Function.Injective (fun g : Matrix κ κ A => res b g) ∧ ∀ g : Matrix κ κ A, IsUnit (res b g).det → IsUnit g := by sorry
