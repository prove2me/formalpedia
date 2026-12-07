-- Prove2me | Theorems.hex_c7.hex_ab.Thm_GlobalTheory_ThLiftCusp_norm_lift_sub_le
-- name    : GlobalTheory.ThLiftCusp.norm_lift_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:54.181021+00:00
-- url     : https://prove2.me/theorems/c7ab0b16-1e8d-5f33-b541-35cf8c7b268a
-- title:
--   Th Lift Cusp: norm lift sub le
-- statement:
--   The Th Lift Cusp construction uses the norm lift sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCuspFunOfApprox.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCuspFunOfApprox.lean#L31-L57

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_21.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfTendstoModerateGrowthSize
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_2a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HorizontalThetaLevelSecondStatement
import Definitions.hex_38.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfApprox
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.ThLiftCusp

theorem GlobalTheory.ThLiftCusp.norm_lift_sub_le {X H : Type} [MeasurableSpace X] (μ : Measure X) (K K' : H → X → ℂ) (φ φ' : X → ℂ)
    (u : H → ℝ) (w : X → ℝ) (C e δ : ℝ) (hC : 0 ≤ C) (he : 0 ≤ e) (hu : ∀ h, 0 ≤ u h)
    (hK : ∀ h x, ‖K h x‖ ≤ C * u h * w x) (hKK : ∀ h x, ‖K' h x - K h x‖ ≤ e * u h * w x)
    (h1 : Integrable (fun x => w x * ‖φ x‖) μ) (h2 : Integrable (fun x => w x * ‖φ' x - φ x‖) μ)
    (hδ : ∫ x, w x * ‖φ' x - φ x‖ ∂μ ≤ δ)
    (hA : ∀ h, Integrable (fun x => K' h x * φ' x) μ) (hB : ∀ h, Integrable (fun x => K h x * φ x) μ) (h : H) :
    ‖∫ x, K' h x * φ' x ∂μ - ∫ x, K h x * φ x ∂μ‖ ≤ u h * (e * ∫ x, w x * ‖φ x‖ ∂μ + (e + C) * δ) := by sorry
