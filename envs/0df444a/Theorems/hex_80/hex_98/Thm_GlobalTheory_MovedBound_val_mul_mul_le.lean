-- Prove2me | Theorems.hex_80.hex_98.Thm_GlobalTheory_MovedBound_val_mul_mul_le
-- name    : GlobalTheory.MovedBound.val_mul_mul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:29:04.618248+00:00
-- url     : https://prove2.me/theorems/809874a4-1f71-5147-b37c-c9c6d5eeacb7
-- title:
--   Moved Bound: val mul mul le
-- statement:
--   The Moved Bound construction uses the val mul mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridMovedTensorBoundedSupportLocallyConstant.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridMovedTensorBoundedSupportLocallyConstant.lean#L45-L54

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_a8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
open GlobalTheory GlobalTheory.MovedBound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.MovedBound.val_mul_mul_le {a b c d : Type*} [Fintype b] [Fintype c] (P : Matrix a b k) (X : Matrix b c k)
    (Q : Matrix c d k) (p x q : ValueGroupWithZero k) (hP : ∀ r s, valuation k (P r s) ≤ p)
    (hX : ∀ r s, valuation k (X r s) ≤ x) (hQ : ∀ r s, valuation k (Q r s) ≤ q) (r : a) (s : d) :
    valuation k ((P * X * Q) r s) ≤ p * x * q := by sorry
