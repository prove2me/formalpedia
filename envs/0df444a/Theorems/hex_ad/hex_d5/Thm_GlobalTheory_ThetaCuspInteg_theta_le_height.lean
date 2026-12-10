-- Prove2me | Theorems.hex_ad.hex_d5.Thm_GlobalTheory_ThetaCuspInteg_theta_le_height
-- name    : GlobalTheory.ThetaCuspInteg.theta_le_height
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:35:56.242725+00:00
-- url     : https://prove2.me/theorems/add5655a-7cea-524c-8ab7-ad177468d809
-- title:
--   Theta Cusp Integ: theta le height
-- statement:
--   The Theta Cusp Integ construction uses the theta le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelIntegrableOnFundamentalDomain.lean#L34-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelIntegrableOnFundamentalDomain.lean#L34-L83

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_4a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralFundamentalDomainLeOfMeetsOrbitsStatement
import Definitions.hex_cd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianWittIndexLeNegativeSignatureStatement
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_4a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilThetaLevelPolynomialInHeightStatement
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevSeminormWeilThetaPolynomialInHeightStatement
import Definitions.hex_ec.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittFrameTorusEqLeviElementStatement
import Definitions.hex_3c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviThetaValueLeDetMulRationalSumStatement
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfPowerDetAbsRealDiagonalTorusStatement
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMixedCoordinateSumRapidDecayStatement
import Definitions.hex_ef.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelIntegrableOnFundamentalDomain
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ThetaCuspInteg

theorem GlobalTheory.ThetaCuspInteg.theta_le_height {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (hθ : IsInfFam θ) (ε : Bool) (M X : HSp D)
    (χ χ' : (Formalism.L2.Theta.AE D)ˣ →* Circle) (ω : WRep M X) (hω : IsWeil ψ ε M X χ χ' ω) (Φ : WO M X → ℂ)
    (hΦ : IsThetaFunO ψ (sgn ε M) X Φ) (τ₀ : D.what₂.Tau)
    (hvan : ∀ (g : GA D M) (h : GA D X) (S₀ : HSp D) (r : ℕ) (d : GlobalTheory.MixModel.HypDec (sgn ε M) S₀ r)
      (μ' : Measure (Mx D X.rank r)) (𝓕' : Set (Mx D X.rank r)), IsCovolOne (GlobalTheory.MixModel.ratMx D X.rank r) μ' 𝓕' →
      ∀ (x : Mx D X.rank r) (i : Fin r), (∀ j, compAt θ τ₀ x j i = 0) → d.mixS X ψ μ' 𝓕' (ω (g, h) Φ) x 0 = 0)
    (r : ℕ) (Xf Yf : Matrix (Fin M.rank) (Fin r) D.host.E) (hW : GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig M.gram Xf Yf)
    (Ω C₀ : Set (GA D M)) (K : Subgroup (GA D M)) (c : ℝ) (hC₀ : IsCompact C₀) (hK : IsCompact (K : Set (GA D M)))
    (hc : 0 < c)
    (hsub : ∀ p ∈ Ω, ∀ t ∈ GlobalTheory.SiegelSet.cone r c, ∀ a, GlobalTheory.SiegelSet.IsTorusElt D.sp.cm.sig M.gram Xf Yf t a →
      a⁻¹ * p * a ∈ C₀) (h : GA D X) :
    ∃ B : ℝ, ∀ p ∈ Ω, ∀ t ∈ GlobalTheory.SiegelSet.cone r c, ∀ a, GlobalTheory.SiegelSet.IsTorusElt D.sp.cm.sig M.gram Xf Yf t a →
      ∀ k ∈ K, ‖thetaKO ω (p * a * k) h Φ‖ₑ ≤ ENNReal.ofReal B := by sorry
