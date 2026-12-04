-- Prove2me | Theorems.hex_d7.hex_78.Thm_CompanionTheory_D_Upq_Coef_coef_eq_cf
-- name    : CompanionTheory.D.Upq.Coef.coef_eq_cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:32:40.245805+00:00
-- url     : https://prove2.me/theorems/d7784634-3cac-59b9-9cc6-19ea77a09d78
-- title:
--   Coef: coef eq cf
-- statement:
--   The Coef construction uses the coef eq cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/UniformCoefficientBounds/CoefGen.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/UniformCoefficientBounds/CoefGen.lean#L71-L79

import Mathlib
import Definitions.hex_69.hex_45.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefCC
import Definitions.hex_b1.hex_02.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefGen
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open CompanionTheory.D.Upq.Sm Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.D.Upq.Coef.coef_eq_cf {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (μG : Measure (Formalism.QuantumDeterminants.Mt k r))
    (A : JDat k r Wp Wq) : A.coef μG = cf A.σ (((A.scal μG : ℝ) : ℂ) •
      (innerSL ℂ (A.l' A.w0)).smulRight (A.l A.w0)) A.w0 A.w0 := by sorry
