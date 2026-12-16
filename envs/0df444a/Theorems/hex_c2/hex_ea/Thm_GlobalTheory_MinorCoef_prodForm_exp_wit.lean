-- Prove2me | Theorems.hex_c2.hex_ea.Thm_GlobalTheory_MinorCoef_prodForm_exp_wit
-- name    : GlobalTheory.MinorCoef.prodForm_exp_wit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:10:40.22022+00:00
-- url     : https://prove2.me/theorems/c2ea20a6-3c51-531b-a245-c8ecef604899
-- title:
--   Minor Coef: prod Form exp wit
-- statement:
--   The Minor Coef construction uses the prod Form exp wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L246-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L246-L260

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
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

theorem GlobalTheory.MinorCoef.prodForm_exp_wit {ι : Type} [Fintype ι] [DecidableEq ι] (hS : S = Q) (h : P ≤ R) (h' : Q ≤ S) (k k' : ι → ℕ)
    {Y : ι → Mat R S} (hY : ∀ w, IsKC (Y w)) (c : ι → ℂ) (e₁ e₂ e₃ : ι → ℤ) (h₁ : ∀ w, e₁ w = k w)
    (h₂ : ∀ w, (e₂ w : ℂ) = ((P : ℂ) - Q) / 2 + c w) (h₃ : ∀ w, (e₃ w : ℂ) = k' w + ((Q : ℂ) - P) / 2 + c w)
    {U : Module.End ℂ (⨂[ℂ] _ : ι, Pol P Q R S)}
    (hU : IsExp (sumPl (V := fun _ : ι => Pol P Q R S) fun w => fockAct2 P Q R S (Y w) + (c w * (Y w).trace) • 1) U) :
    GlobalTheory.TensIrr.prodForm (V := fun _ : ι => Pol P Q R S) (fun _ => evZ (base P Q R S))
      (U (PiTensorProduct.tprod ℂ fun w => GlobalTheory.KFixIrr.LowMinor.wit P Q R S h h' (k w) (k' w))) =
      ∏ w, GlobalTheory.HwCoef.coef P (e₁ w) (e₂ w) (e₃ w) (NormedSpace.exp (Y w)) := by sorry
