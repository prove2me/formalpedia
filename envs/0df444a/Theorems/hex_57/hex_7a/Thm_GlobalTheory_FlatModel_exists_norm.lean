-- Prove2me | Theorems.hex_57.hex_7a.Thm_GlobalTheory_FlatModel_exists_norm
-- name    : GlobalTheory.FlatModel.exists_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:39:52.437954+00:00
-- url     : https://prove2.me/theorems/577a4cc5-4431-5e2e-8938-cd43f1655405
-- title:
--   Flat Model: exists norm
-- statement:
--   The Flat Model construction uses the exists norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionFlatWeight.lean#L193-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionFlatWeight.lean#L193-L217

import Mathlib
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPointStatement
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropZStatementStatement
import Definitions.hex_60.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverStatementHoldsStatement
import Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHoldsStatement
import Definitions.hex_53.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionStatementHoldsStatement
import Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStatementHoldsStatement
import Definitions.hex_2c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPointStatement
import Definitions.hex_5b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericStatementOfCanonicalExtensionStatement
import Definitions.hex_11.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHoldsStatement
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparisonStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparisonStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHoldsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHoldsStatement
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundStatementHoldsStatement
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBoundStatement
import Definitions.hex_2b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHoldsStatement
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectednessStatement
import Definitions.hex_1d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHoldsStatement
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionFlatWeight
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_BiextSym_exists_norm
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_ChartFrames_exists_norm
import Theorems.hex_5f.hex_43.Thm_GlobalTheory_CurveEndo_exists_norm
import Theorems.hex_55.hex_58.Thm_GlobalTheory_EvenTriv_exists_norm
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_59.hex_44.Thm_GlobalTheory_LabelsAgree_exists_norm
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_e1.hex_ef.Thm_GlobalTheory_PullGenG_exists_norm
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_QuotientNorm_exists_norm
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_2d.hex_a2.Thm_GlobalTheory_TorsFrame_exists_norm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
  {Y : Model Xo' c' (c'.V W).subtype} {r : Xo'.XF c' ⟶ Xo.XF c} {ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _)}
  {hle : c.F ≤ c'.F} {r₀ : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r₀} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
  {la : HeightOneSpectrum (𝓞 c.F)} {p : ℕ} [Fact p.Prime] {Xw : Y.X.Opens}

theorem GlobalTheory.FlatModel.exists_norm (hCov : CoverSt) (hC : ChartSt) (hP : ProjSt) (hLat : LatSt) (hT : HTLocSt) (hG : GenSt) (hEx : ExSt)
    (hLift : LiftSt) (hPt : PtSt) (hGl : GlueSt) (hL : Laws U x) (s : ArchSec U x Z (flatWt Dw τ))
    (hp : (p : 𝓞 c.F) ∈ la.asIdeal) : ∃ ρ : ℝ, ∀ [Algebra c.F ℂ_[p]] (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ)
      (y₀ : IntFr Xo c T io), OverLa la T.V io e → algOn Z T io y₀ →
      ∀ (k : letI := io.toAlgebra; T.Fr →ₐ[c.F] ℂ_[p]) (y : FrPt Xo c ℂ_[p]), IsHTFrameCp p y₀ k y →
        evR Xo c s.sig y ≠ 0 ∧ ‖evR Xo c s.sig y‖ = ρ := by sorry
