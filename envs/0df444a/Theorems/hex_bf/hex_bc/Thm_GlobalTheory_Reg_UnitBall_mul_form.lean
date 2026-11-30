-- Prove2me | Theorems.hex_bf.hex_bc.Thm_GlobalTheory_Reg_UnitBall_mul_form
-- name    : GlobalTheory.Reg.UnitBall.mul_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:34:39.504889+00:00
-- url     : https://prove2.me/theorems/bfbcdba0-b14d-50fc-9676-55b163b38f83
-- title:
--   Unit Ball: mul form
-- statement:
--   The Unit Ball construction uses the mul form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L373-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L373-L378

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))

theorem GlobalTheory.Reg.UnitBall.mul_form (w₀ : B.Cusp j wL) (k : ℕ) (F : B.Cusp j (addL (wt0 D j) wL k)) :
    ∃ H : B.Cusp j (addL (wt0 D j) wL (k + 1)), X.inc _ H = X.inc wL w₀ * X.inc _ F := by sorry
