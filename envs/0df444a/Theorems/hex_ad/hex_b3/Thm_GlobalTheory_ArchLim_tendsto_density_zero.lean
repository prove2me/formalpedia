-- Prove2me | Theorems.hex_ad.hex_b3.Thm_GlobalTheory_ArchLim_tendsto_density_zero
-- name    : GlobalTheory.ArchLim.tendsto_density_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:03:13.401187+00:00
-- url     : https://prove2.me/theorems/adb388bc-c8b2-5314-bb76-a63b57f69635
-- title:
--   Arch Lim: tendsto density zero
-- statement:
--   The Arch Lim construction uses the tendsto density zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZero.lean#L256-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZero.lean#L256-L265

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_fa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatLinearCombination
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_30.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincareStatement
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothClosureReducedSubschemeMapStatement
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLiftBisStatement
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixPullbackCellStatement
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeIntegralDensityStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormulaStatement
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityIntegralLinearCombinationStatement
import Definitions.hex_22.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityPushforwardIntegralStatement
import Definitions.hex_64.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignedDensityPartitionStatement
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityCurvatureBoundStatement
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicFrameNearBoundaryStatement
import Definitions.hex_fa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenCurvatureTendstoHodgeStatement
import Definitions.hex_15.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSecondChernHodgeVanishesStatement
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingNormBoundStatement
import Definitions.hex_fb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingRestrictSubvarietyStatement
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSectionDifferenceBoundStatement
import Definitions.hex_28.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPotentialSectionBoundedStatement
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactProjectiveAnalyticStatement
import Definitions.hex_a8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryStrataSubvarietyStatement
import Definitions.hex_23.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrataStatement
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularIntegralBoundaryPotentialStatement
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermTendstoZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.Cartier GlobalTheory.Published GlobalTheory.VdmWd
open GlobalTheory GlobalTheory.ArchLim

theorem GlobalTheory.ArchLim.tendsto_density_zero {e : ℕ} {Θ : ℝ → V (e + 2) → V (e + 2) → V (e + 2) → V (e + 2) → ℂ}
    {A : ℝ → Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ} {A₀ : Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ}
    (hΘ : ∀ a b c d, Tendsto (fun R => Θ R a b c d) atTop (𝓝 0)) (hA : ∀ a b, Tendsto (fun R => A R a b) atTop (𝓝 (A₀ a b))) :
    Tendsto (fun R => secondChernDensity e (Θ R) (A R)) atTop (𝓝 0) := by sorry
