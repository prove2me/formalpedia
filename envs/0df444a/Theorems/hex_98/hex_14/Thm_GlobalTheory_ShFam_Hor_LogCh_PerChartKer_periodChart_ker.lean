-- Prove2me | Theorems.hex_98.hex_14.Thm_GlobalTheory_ShFam_Hor_LogCh_PerChartKer_periodChart_ker
-- name    : GlobalTheory.ShFam.Hor.LogCh.PerChartKer.periodChart_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:27:37.101521+00:00
-- url     : https://prove2.me/theorems/9814bceb-d366-5572-8aeb-caa784f76ed8
-- title:
--   Per Chart Ker: period Chart ker
-- statement:
--   The Per Chart Ker construction uses the period Chart ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombMatMulVecIntCast.lean#L252-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombMatMulVecIntCast.lean#L252-L320

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMatAddMul
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixBoundaryExtensionMonodromyPosSemidefStatement
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstIntegralCoordsLatticeSection
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalytic
import Definitions.hex_86.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasis
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependent
import Definitions.hex_22.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoisotropicSublatticeOfTorsionCount
import Definitions.hex_8f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphicStatement
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexMatrixEqOfHermFormImEqRealSpanStatement
import Definitions.hex_8a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntMatrixTransposeNegStatement
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntCombinationEqConjMulStatement
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormImIntCombinationDotProductStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffMatrixMulEqOfSameIntCombinationsStatement
import Definitions.hex_4e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalSymplecticBasisAdaptedCoisotropicStatement
import Definitions.hex_49.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntIsometryFixingRowSpaceSymplecticShiftStatement
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorRatMatricesStatement
import Definitions.hex_d8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsRationalCombinationFrameStatement
import Definitions.hex_d3.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnRationalFramePeriodMatrixLogCoveStatement
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetRationalCombinationFrameClosedBallStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefImPartOnPolydiscOfPuncturedCoverStatement
import Definitions.hex_99.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotPeriodMatrixIntVecContinuousBoundaryStatement
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIntKernelPsdBlockNotPosDefStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOnBallOfEqOnPunctPolydiscCoveringExpImageStatement
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodChartRescaleBallToUnitPolydiscStatement
import Definitions.hex_20.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombMatMulVecIntCast
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.PerChartKer

theorem GlobalTheory.ShFam.Hor.LogCh.PerChartKer.periodChart_ker : ∀ (n a g r₀ r : ℕ) (ha : a ≤ n) (K : (Fin n → ℂ) → Set (Fin g → ℂ)) (ζ : (Fin n → ℂ) → Fin r₀ → Fin g → ℂ) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (M : Matrix (Fin r) (Fin r) ℤ), IsLatFam (Metric.ball 0 1) K → AnalyticOnNhd ℂ ζ (Metric.ball 0 1) → (∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, LinearIndependent ℝ (ζ z)) → (∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ i, ζ z i ∈ K z) → IsLatBasis (K 0) (ζ 0) → (∀ j : Fin g, ∃ i, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, ζ z i = Pi.single j 1) → ContinuousOn lam (logDom n a) → (∀ s ∈ logDom n a, LinearIndependent ℤ (lam s) ∧ Submodule.span ℝ (Set.range (lam s)) = ⊤ ∧ ∀ w, w ∈ K (logExp a s) ↔ ∃ m : Fin r → ℤ, w = ∑ j, m j • lam s j) → (∀ s ∈ logDom n a, ∃ Hm : Matrix (Fin g) (Fin g) ℂ, Hm.IsHermitian ∧ (∀ u : Fin g → ℂ, u ≠ 0 → 0 < (hermForm Hm u u).re) ∧ ∀ s' ∈ logDom n a, logExp a s' = logExp a s → ∀ i j, (hermForm Hm (lam s' i) (lam s' j)).im = M i j) → (∀ N : ℕ, 0 < N → ∃ S : Set (Fin r₀ → ZMod N), N ^ r₀ * Nat.card S = N ^ (2 * g) ∧ ∀ u u' : Fin r₀ → ℤ, (fun j => (u j : ZMod N)) ∈ S → ∀ s ∈ logDom n a, ∀ Hm : Matrix (Fin g) (Fin g) ℂ, (∀ i j, (hermForm Hm (lam s i) (lam s j)).im = M i j) → ∃ m : ℤ, (hermForm Hm (∑ i, u i • ζ (logExp a s) i) (∑ j, u' j • ζ (logExp a s) j)).im = N * m) → ∃ (rk : ℕ) (τ₀ : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (P : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (ρ d : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 0 < d ∧ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.IsPeriodChart rk τ₀ B ∧ (∀ i j, DifferentiableOn ℂ (fun z => P z i j) (Metric.ball 0 ρ)) ∧ (∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, IsUnit (P z).det) ∧ (∀ s ∈ logDom n a, logExp a s ∈ Metric.ball (0 : Fin n → ℂ) ρ → ∀ Hm : Matrix (Fin g) (Fin g) ℂ, (∀ i j, (hermForm Hm (lam s i) (lam s j)).im = M i j) → (P (logExp a s))ᵀ * Hm * (P (logExp a s))ᵀᴴ = ((d : ℝ) : ℂ) • (GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.hodgeGram ha τ₀ B (ρ⁻¹ • logExp a s))⁻¹) ∧ ∃ Dn : ℕ, 0 < Dn ∧ ∀ s ∈ logDom n a, logExp a s ∈ Metric.ball (0 : Fin n → ℂ) ρ → ∀ large₂ : Fin a → ℂ, (∀ k, s (Fin.castLE ha k) = large₂ k + ((Real.log ρ : ℝ) : ℂ)) → ∀ m m' : Fin g → ℤ, P (logExp a s) *ᵥ ((Dn : ℂ) • ((fun i => (m i : ℂ)) + GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.period τ₀ B (ρ⁻¹ • logExp a s) large₂ *ᵥ fun i => (m' i : ℂ))) ∈ K (logExp a s) := by sorry
