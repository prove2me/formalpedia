-- Prove2me | Theorems.hex_59.hex_d4.Thm_GlobalTheory_LiftClassSumTwist_thF_eq_classSum
-- name    : GlobalTheory.LiftClassSumTwist.thF_eq_classSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:20:35.728561+00:00
-- url     : https://prove2.me/theorems/59d4c6e3-8998-5930-9d7e-f6c3ee376a6a
-- title:
--   Lift Class Sum Twist: th F eq class Sum
-- statement:
--   The Lift Class Sum Twist construction uses the th F eq class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftTwistLevelFormEqUnitMulClassSum.lean#L165-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftTwistLevelFormEqUnitMulClassSum.lean#L165-L185

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Definitions.hex_9f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumPrincipalLevelEqConstMulClassSum
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftTwistLevelFormEqUnitMulClassSum
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_LiftUnfold_thF_eq_classSum
import Theorems.hex_57.hex_b6.Thm_GlobalTheory_OneMapRef_thF_eq_classSum
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LiftClassSumTwist
open GlobalTheory.FlatVecSum GlobalTheory.LiftClassSumPrinc

theorem GlobalTheory.LiftClassSumTwist.thF_eq_classSum : ∀ (D : D7) (X : RealSide D) (j : Fin D.R.m) (B : Base (Vc D j) (Wc D j)), B.Good → BaseOf X.R.toRealDat j B → ∀ (ψ : Twist D Circle) (t : X.T), ψ.Good → B.admitted ψ.Q → IsTupOf X.R.toRealDat B ψ t →
  ∀ ω : PairRep (Vc D j) (Wc D j), B.IsWeil ψ.chi ω → ∀ (I : Type) [Fintype I] (rep : I → GA D (Vc D j)), IsClassSystem (Vc D j) (B.levJ ψ) rep → ∀ (u : ∀ τ, lowT (X.R.MW j (sg0 D X.A3.A)) τ),
  ∃ (z : GA D (Vc D j)) (a : ℂ), IsCentAt j (X.R.Q t) z ∧ UnitOff (GlobalTheory.TwistField.tupPrime X.R.toRealDat t) a ∧ ∀ y : (X.R.HV j t).H,
    (fun h => X.R.ioP j (PiTensorProduct.tprod ℂ u) ((X.R.HV j t).e y h)) ∈ B.formsC ψ →
    X.R.thF j t y (fun τ => (u τ : ↥((X.R.MW j (sg0 D X.A3.A)).sm τ))) =
      a • B.classSum ω ψ rep (fun h => X.R.ioP j (PiTensorProduct.tprod ℂ u) ((X.R.HV j t).e y (h * finPt (Vc D j) z))) := by sorry
