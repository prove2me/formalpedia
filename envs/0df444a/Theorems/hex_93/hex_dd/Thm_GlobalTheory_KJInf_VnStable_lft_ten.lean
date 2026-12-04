-- Prove2me | Theorems.hex_93.hex_dd.Thm_GlobalTheory_KJInf_VnStable_lft_ten
-- name    : GlobalTheory.KJInf.VnStable.lft_ten
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:09:55.029292+00:00
-- url     : https://prove2.me/theorems/93dda8b5-0f54-54f1-884e-cd8350100d6c
-- title:
--   Vn Stable: lft ten
-- statement:
--   The Vn Stable construction uses the lft ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStabl.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStabl.lean#L20-L22

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitary
import Definitions.hex_85.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStabl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.VnStable
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem GlobalTheory.KJInf.VnStable.lft_ten (g : ι → Matrix (Fin a) (Fin a) ℂ) (f : ι → MvPolynomial (Fin a × Fin a) ℂ) :
    lft g (ten f) = ten (fun τ => Formalism.GradedWeylDivisibility.rowAct ℂ (g τ) (f τ)) := by sorry
