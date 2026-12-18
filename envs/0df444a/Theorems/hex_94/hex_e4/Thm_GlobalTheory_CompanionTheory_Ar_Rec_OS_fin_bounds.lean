-- Prove2me | Theorems.hex_94.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Rec_OS_fin_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.OS.fin_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:15.104871+00:00
-- url     : https://prove2.me/theorems/94e4229a-d696-5f56-822f-18b92776e072
-- title:
--   OS: fin bounds
-- statement:
--   The OS construction uses the fin bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemPtsOverOfMemMcPts.lean#L186-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemPtsOverOfMemMcPts.lean#L186-L316

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
import Definitions.hex_08.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBoundStatement
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_24.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformLawsRootModelBoundStatement
import Definitions.hex_70.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFormValuationEmbeddingStatement
import Definitions.hex_f8.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormOffVarietyMulStatement
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_ea.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspLatticeMulComponentSectionStatement
import Definitions.hex_7b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointValuesInValueSetStatement
import Definitions.hex_ac.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelLawsSectionVolumeBoundStatement
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Published_GoodChernNumbers_line
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.OS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Rec.OS.fin_bounds (hG : Top.Given) [IsGalois ℚ E] (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c)
    (e : Comp Xo c → Rul Xo c) (hL : CompLaws U h e) (hU : Ref.UnifAll Xo c)
    {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) (SS : Finset ℕ)
    (RM : Top.RootModel (CMType H) (Dw.p + Dw.q))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys)
    (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (Z : Comp Xo c) (Rd : Reading Fr h Z)
    (hOm : Or.𝔐.OmVB) (hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ SS)
    (a₁ a' aτ : WZ E) (w : CMType H → ℤ) {x : ℝ} (F : FlatSec U x (e Z) (flatZ H w)) (μ m : ℕ)
    (τ : Rul Xo c) (n : ℕ) (ω : Fin n → Rul Xo c) (n₁ n' nτ nσ : Option (RootIx Dw) → ℤ)
    (Λ : ℝ) (G : Small.GenModel RM Λ) (ei : G.I ≃ Fin n) (ep bτ b : ℕ → ℝ) (c₀ ρ : ℝ)
    (hn₁ : ∀ j, (n₁ j : ℝ) = RM.coef (towerWt Dw a₁) 0 j) (hn' : ∀ j, (n' j : ℝ) = RM.coef (towerWt Dw a') 0 j)
    (hnτ : ∀ j, (nτ j : ℝ) = RM.coef (towerWt Dw aτ) 0 j)
    (hnσ : ∀ j, (nσ j : ℝ) = RM.coef (towerWt Dw (flatZ H w)) 0 j)
    (hrel : ∀ j, ((8 * μ : ℕ) : ℤ) * n₁ j = ((8 * μ : ℕ) : ℤ) * n' j + ((3 * μ : ℕ) : ℤ) * nτ j + (m : ℤ) * nσ j)
    (hτsec : τ ∈ secZ Xo c aτ)
    (hspanZ : Submodule.span ℤ (Set.range ω) = (latOn U h a₁ Z).restrictScalars ℤ)
    (hGw : ∀ j, G.w j = Fr.rd (ω (ei j)) * ∏ r', Or.e r' ^ (-n₁ (some r')))
    (hc₀ : c₀ ≤ 3 * ρ)
    (hfin : ∀ (p : ℕ), p.Prime → ∀ la : HeightOneSpectrum (𝓞 c.F), (p : 𝓞 c.F) ∈ la.asIdeal →
      (Ref.pjSys Xo c).RefBound (cuspZ Xo c U a₁) la (ramOverZ la * ep p) c₀ (Ref.phU Xo c la) ∧
      -F.cFin la ≤ ramOverZ la * b p ∧
      ∀ y : (Ref.pjSys Xo c).Pt la, 0 ≤ Ref.phU Xo c la y ∧
        ((8 * ρ * Ref.phU Xo c la y - ramOverZ la * bτ p : ℝ) : EReal) ≤ (Ref.pjSys Xo c).val y τ) :
    ∃ u : MRing RM.ι, Small.IsFormOff (mCoordIdeal RM.y) u ∧ ∀ (p : ℕ) [Fact p.Prime],
      Small.FinBounds RM.y G.w (Top.combLine (RM.line 1) n₁).a (Top.combLine (RM.line 1) n').a
        (Top.combLine (RM.line 1) nτ).a (Top.combLine (RM.line 1) nσ).a
        (Fr.rd τ * ∏ r', Or.e r' ^ (-nτ (some r'))) (Fr.rd F.s * ∏ r', Or.e r' ^ (-nσ (some r')))
        (8 * μ) (3 * μ) m u p (ep p)
        ((if p ∈ SS then 1 / ((p : ℝ) - 1) + (if p = 2 then 1 else 0) +
            (padicValInt p (discr E) : ℝ) / Module.finrank ℚ E else 0) * Top.l1 (towerWt Dw a') + 3 * bτ p / 8)
        (b p) := by sorry
