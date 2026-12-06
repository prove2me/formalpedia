-- Prove2me | Theorems.hex_79.hex_e5.Thm_GlobalTheory_Shares_LeadDeep_coeff_eq_zero
-- name    : GlobalTheory.Shares.LeadDeep.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:53:49.234481+00:00
-- url     : https://prove2.me/theorems/79e50bed-dedf-5676-b15d-ba068b70ae05
-- title:
--   Lead Deep: coeff eq zero
-- statement:
--   The Lead Deep construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeadingProductsIndependentModuloDeepProducts.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeadingProductsIndependentModuloDeepProducts.lean#L108-L142

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_41.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeadMCoeffEqZero
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumMultiLtSucc
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingProductsIndependentModuloDeepProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.LeadDeep

theorem GlobalTheory.Shares.LeadDeep.coeff_eq_zero {Y : Type} {δ D m : ℕ} (T a : ℕ) (xs : Fin δ → Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ))
    (hch : ∀ q, ∃ (n : ℕ) (hn : n = D) (φ : V n → Y) (U : Set (V n)), IsOpen U ∧ 0 ∈ U ∧ φ 0 = xs q ∧
      (∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U) ∧ DifferentiableOn ℂ (fun z => w0 (φ z)) U ∧
      (∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U) ∧ (∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) ∧
      (∀ k, s k (xs q) = 0) ∧ w0 (xs q) ≠ 0 ∧
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s (Fin.cast hn k) (φ z) / w0 (φ z) : V n)) 0).det ≠ 0)
    (hθ : LinearIndependent ℂ (vals xs θ)) (c : (Fin D → ℕ) → Fin m → ℂ)
    (hmem : (fun y => ∑ α ∈ multiLt D a, ∑ k, c α k * (∏ q, s q y ^ α q) * w0 y ^ (T - ∑ q, α q) * θ k y) ∈
      Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    ∀ α ∈ multiLt D a, ∀ k, c α k = 0 := by sorry
