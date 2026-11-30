-- Prove2me | Theorems.hex_55.hex_2f.Thm_GlobalTheory_DimPartsTest_dimParts_of_good_idempotent_zero
-- name    : GlobalTheory.DimPartsTest.dimParts_of_good_idempotent_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:04.936462+00:00
-- url     : https://prove2.me/theorems/552f5967-ce88-5c11-8511-7fa76d2bd08d
-- title:
--   Dim Parts Test: dim Parts of good idempotent zero
-- statement:
--   The Dim Parts Test construction uses the dim Parts of good idempotent zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L117-L121

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DimPartsTest.dimParts_of_good_idempotent_zero (h0 : D.ntypes.e0 = 0) : DimensionDecompositionAtBasePrime D := by sorry
