-- Prove2me | Theorems.hex_a2.hex_30.Thm_GlobalTheory_HodgeChTwo_hodgeGram_of_zero
-- name    : GlobalTheory.HodgeChTwo.hodgeGram_of_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:16.30178+00:00
-- url     : https://prove2.me/theorems/a2306253-4a2a-5411-a2e6-c7a0e295fc12
-- title:
--   Hodge Ch Two: hodge Gram of zero
-- statement:
--   The Hodge Ch Two construction uses the hodge Gram of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSecondChernHodgeVanishes.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSecondChernHodgeVanishes.lean#L24-L47

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarLocalChartEstimate
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_6c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormulaStatement
import Definitions.hex_87.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSecondChernHodgeVanishes
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_15.hex_87.Thm_GlobalTheory_ShFam_Cell_InCell_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
open GlobalTheory GlobalTheory.HodgeChTwo

theorem GlobalTheory.HodgeChTwo.hodgeGram_of_zero {n g rk : ℕ} {τ₀ : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    {B : Fin 0 → Matrix (Fin g) (Fin g) ℤ} (h0 : 0 ≤ n) (hP : GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.IsPeriodChart rk τ₀ B)
    {z : Fin n → ℂ} (hz : z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.polydisc n 1) :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.hodgeGram h0 τ₀ B z = (τ₀ z).map (fun c => ((c.im : ℝ) : ℂ)) ∧
      ((τ₀ z).map (fun c => ((c.im : ℝ) : ℂ))).PosDef := by sorry
