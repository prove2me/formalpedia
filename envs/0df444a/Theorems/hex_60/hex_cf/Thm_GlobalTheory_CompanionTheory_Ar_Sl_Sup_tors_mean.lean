-- Prove2me | Theorems.hex_60.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_tors_mean
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Sup.tors_mean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:51:00.785465+00:00
-- url     : https://prove2.me/theorems/60cf5a37-d38f-5201-83b1-986e63705cd7
-- title:
--   Sup: tors mean
-- statement:
--   The Sup construction uses the tors mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsThetaSupBoundLogMean.lean#L190-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsThetaSupBoundLogMean.lean#L190-L311

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_70.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordWeak
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Definitions.hex_74.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNormStatement
import Definitions.hex_2c.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBoundStatement
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMean
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Sup
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Sl.Sup.tors_mean (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (f : ∀ σ, D.Frame σ)
    (θ : (L →+* ℂ) → (Fin D.g → ℂ) → ℂ) (hθ : ∀ σ, (f σ).IsFn th (θ σ)) (b c : (L →+* ℂ) → ℝ)
    (hb : ∀ σ, 0 < b σ)
    (h : ∀ σ, ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin D.g → ℂ),
      (∀ i, (m : ℂ) • r i ∈ (f σ).u.Λ ∧ θ σ (r i) ≠ 0) →
      (∀ w : Fin D.g → ℂ, (m : ℂ) • w ∈ (f σ).u.Λ → θ σ w ≠ 0 → ∃! i, w - r i ∈ (f σ).u.Λ) →
      Nonempty Ix ∧ (Fintype.card Ix : ℝ) * c σ ≤ ∑ i, -Real.log ((f σ).nrm 1 (θ σ) (r i) / b σ)) :
    ∑ σ, c σ ≤ ∑ σ, Real.log (b σ) := by sorry
