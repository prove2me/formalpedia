-- Prove2me | Theorems.hex_92.hex_58.Thm_GlobalTheory_LevelSeries_SerId_exists_expansion
-- name    : GlobalTheory.LevelSeries.SerId.exists_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:29.539758+00:00
-- url     : https://prove2.me/theorems/9258ccb7-7918-55d2-8b48-eb2dd090d6e0
-- title:
--   Ser Id: exists expansion
-- statement:
--   The Ser Id construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFormsThetaShortSeriesIdentity.lean#L173-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFormsThetaShortSeriesIdentity.lean#L173-L208

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_17.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqRootIdentity
import Definitions.hex_f4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspCoefficient
import Definitions.hex_d7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddAllOfThetaSumOnCover
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisIntegralCoords
import Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefMapSmulMap
import Definitions.hex_70.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureTensorOTransSumLin
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFormsThetaShortSeriesIdentity
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_ArcPts_WeightZero_exists_expansion
import Theorems.hex_3d.hex_7f.Thm_GlobalTheory_FieldBaseChange_exists_expansion
import Theorems.hex_05.hex_e0.Thm_GlobalTheory_GenericIso_LevelIso_exists_expansion
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_3d.Thm_GlobalTheory_QuasiAffineTorus_exists_expansion
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_95.hex_8d.Thm_GlobalTheory_ThFr_IsAdapted_exists_expansion
import Theorems.hex_2e.hex_dd.Thm_GlobalTheory_TorusGrading_exists_expansion
import Theorems.hex_b1.hex_cb.Thm_GlobalTheory_UU_Weight_exists_expansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries GlobalTheory.LevelSeries.SerId

theorem GlobalTheory.LevelSeries.SerId.exists_expansion (F : IntermediateField ℚ ℂ) [NumberField F] (σ : F →+* ℂ) (la : HeightOneSpectrum (𝓞 F))
    (O : Subring ℂ) (hO : ValRing σ la O) {T : Type} (r : T → ℕ) (n : ℕ) (cj : T → T) (isX : T → Prop) (a : T → ℕ → ℕ)
    {I : Type} [Finite I] (u : I → ℂ) (hu : ∀ q, u q ∈ O) (Q : MvPolynomial (Letter T r n) ℂ) (hQ : Q ∈ HHa r n ℂ cj isX a)
    (hQO : ∀ mo, Q.coeff mo ∈ O) :
    ∃ (m : ℕ) (β : Fin m → ℂ) (P : Fin m → I → MvPolynomial (Letter T r n) F), (∀ k, β k ∈ O) ∧
      (∀ k q, P k q ∈ HHa r n F cj isX a ∧ ∀ mo, la.valuation F ((P k q).coeff mo) ≤ 1) ∧
      ∀ q, ∑ k, β k • MvPolynomial.map σ (P k q) = u q • Q := by sorry
