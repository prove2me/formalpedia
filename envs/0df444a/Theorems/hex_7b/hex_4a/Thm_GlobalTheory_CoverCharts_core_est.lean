-- Prove2me | Theorems.hex_7b.hex_4a.Thm_GlobalTheory_CoverCharts_core_est
-- name    : GlobalTheory.CoverCharts.core_est
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:53.307814+00:00
-- url     : https://prove2.me/theorems/7b4ae9e6-da46-5dfa-9cbd-279e73fa0dff
-- title:
--   Cover Charts: core est
-- statement:
--   The Cover Charts construction uses the core est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCompactCoverBounds.lean#L32-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCompactCoverBounds.lean#L32-L148

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponent
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerFormLocallyBoundedStatement
import Definitions.hex_e9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormGaussianWeightFormStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCompactCoverBounds
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverCharts
open Metric

theorem GlobalTheory.CoverCharts.core_est {d m : ℕ} {X : Type} [TopologicalSpace X] (e : OpenPartialHomeomorph X (ReciprocityTheory.L2DbarEstimates.V d))
    (nn : Fin m → X → ℝ) (hn : ∀ i y, 0 ≤ nn i y ∧ nn i y ≤ 1)
    (y₀ : X) (ε A : ℝ) (hA : 0 ≤ A) (g : Fin m → ReciprocityTheory.L2DbarEstimates.V d → ℂ) (F : Fin m → ReciprocityTheory.L2DbarEstimates.V d → ℝ)
    (hloc : ∀ w ∈ ball (e y₀) ε, w ∈ e.target ∧ ∀ i, nn i (e.symm w) ^ 2 = ‖g i w‖ ^ 2 * Real.exp (-F i w) ∧
      |F i w| ≤ A ∧ ∀ w' ∈ ball (e y₀) ε, ‖g i w - g i w'‖ ≤ A * ‖w - w'‖)
    (κ : ℝ) (hκ0 : 0 < κ) (hκρ : κ ≤ ε / 4) (hκc : κ ≤ Real.exp ((Real.exp 1 - A) / 2) / (2 * (A + 1)))
    (y : X) (hy : y ∈ e.source) (hyK : e y ∈ closedBall (e y₀) (ε / 4)) (hpos : ∀ i, 0 < nn i y)
    (w : ReciprocityTheory.L2DbarEstimates.V d)
    (hw : w ∈ ball (e y) (κ * Real.exp (-((Real.exp 1 - Real.log ((∏ i, nn i y) ^ 2)) / 2)))) :
    w ∈ ball (e y₀) ε ∧ (∀ i, 0 < nn i (e.symm w)) ∧
      Real.exp 1 - Real.log ((∏ i, nn i (e.symm w)) ^ 2) ≤
        Real.exp 1 - Real.log ((∏ i, nn i y) ^ 2) + m * (2 * A + Real.log 4) := by sorry
