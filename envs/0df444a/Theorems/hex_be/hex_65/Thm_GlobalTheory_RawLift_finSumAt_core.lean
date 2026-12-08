-- Prove2me | Theorems.hex_be.hex_65.Thm_GlobalTheory_RawLift_finSumAt_core
-- name    : GlobalTheory.RawLift.finSumAt_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:38:29.827858+00:00
-- url     : https://prove2.me/theorems/be651a61-690b-5cd7-86ec-3961cb04d6cc
-- title:
--   Raw Lift: fin Sum At core
-- statement:
--   The Raw Lift construction uses the fin Sum At core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisVec.lean#L83-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisVec.lean#L83-L221

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulRankWLt
import Definitions.hex_55.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryFundamentalDomainVolumePosFiniteStatement
import Definitions.hex_4e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurL2PairingRealFiniteTranslateStatement
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralEqTsumRealPointsLevelCosetTranslatesStatement
import Definitions.hex_83.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLowestKTypeMatrixCoeffSqPosStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisIntegrandFactorisesOnLevelCosetStatement
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimKKapAtWcPos
import Definitions.hex_72.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenLevelGroupFiniteAdelic
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisVec
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem GlobalTheory.RawLift.finSumAt_core (hC : GlobalTheory.Published.CuspRapidDecay) (R : RealDat D A Ks) (F : Face D A) (hL : Laws R F)
    (hRal : RallisConv D) (i : Fin D.R.m) (t : T) (hAdj : AdjFormula R i t) (hLF : LevFix R i t)
    (hFI : FactInf R i t) (hRL : RealLow R i t) (hLP : LevProd R i) (hTL : TransLaws R i)
    (th : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H) (hth : IsRaw R i t th) (μ : Measure (WO (Vc D i) (Wc D i)))
    (𝓕 : Set (WO (Vc D i) (Wc D i))) (hμ : IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓕)
    (hvP : thetaIP μ 𝓕 (R.vP i t) (R.vP i t) ≠ 0) (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) (hv : IsUnitVec R i v)
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ (R.cV i).W) (k0 : Fin n)
    (hk0 : thetaIP μ 𝓕 (jointVec R i t v (b k0)) (jointVec R i t v (b k0)) ≠ 0)
    (x₀ : (R.HW i (sg0 D A)).H) (hx₀ : x₀ ≠ 0) : FinSumAt R i t th μ 𝓕 := by sorry
