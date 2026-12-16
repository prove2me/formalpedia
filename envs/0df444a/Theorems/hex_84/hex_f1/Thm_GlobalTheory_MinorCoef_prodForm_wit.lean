-- Prove2me | Theorems.hex_84.hex_f1.Thm_GlobalTheory_MinorCoef_prodForm_wit
-- name    : GlobalTheory.MinorCoef.prodForm_wit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:49.683103+00:00
-- url     : https://prove2.me/theorems/84f11842-f09f-5987-87e3-dc361e2f7d79
-- title:
--   Minor Coef: prod Form wit
-- statement:
--   The Minor Coef construction uses the prod Form wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L262-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L262-L270

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {P Q R S : ℕ}

theorem GlobalTheory.MinorCoef.prodForm_wit {ι : Type} [Fintype ι] [DecidableEq ι] (hS : S = Q) (h : P ≤ R) (h' : Q ≤ S) (k k' : ι → ℕ) :
    GlobalTheory.TensIrr.prodForm (V := fun _ : ι => Pol P Q R S) (fun _ => evZ (base P Q R S))
      (PiTensorProduct.tprod ℂ fun w => GlobalTheory.KFixIrr.LowMinor.wit P Q R S h h' (k w) (k' w)) = 1 := by sorry
