-- Prove2me | Theorems.hex_4c.hex_ab.Thm_GlobalTheory_DimPartsTest_dimAtWith_zero
-- name    : GlobalTheory.DimPartsTest.dimAtWith_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:54:18.033143+00:00
-- url     : https://prove2.me/theorems/4cabea6a-f1c4-511d-864a-b8893b7dbe9b
-- title:
--   Dim Parts Test: dim At With zero
-- statement:
--   The Dim Parts Test construction uses the dim At With zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/DimPartsOfGoodIdempotentZero.lean#L106-L115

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

theorem GlobalTheory.DimPartsTest.dimAtWith_zero {Pg : Finset (Pl D.host.E)} (P : LevelP Pg D.R.r ℂ) : DimAtWith 0 P := by sorry
