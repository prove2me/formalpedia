-- Prove2me | Theorems.hex_7c.hex_56.Thm_GlobalTheory_PMon_arith
-- name    : GlobalTheory.PMon.arith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:49:46.019936+00:00
-- url     : https://prove2.me/theorems/7c563e8c-3dc9-58e6-bf81-8af33831271c
-- title:
--   PMon: arith
-- statement:
--   The PMon construction uses the arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicMonodromyMatrixFormOfInductionCases.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicMonodromyMatrixFormOfInductionCases.lean#L6-L42

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicMonodromyMatrixFormOfInductionCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per

theorem GlobalTheory.PMon.arith {α : Type} [Fintype α] [DecidableEq α] (f : α → ℤ) (h0 : ∑ z, f z = 0) (hf : f ≠ 0) :
    ∃ x y, x ≠ y ∧ ∑ z, (f z + eps x y z) = 0 ∧ ∑ z, (f z + eps x y z) ^ 2 < ∑ z, f z ^ 2 := by sorry
