-- Prove2me | Theorems.hex_6e.hex_a9.Thm_GlobalTheory_RowSphOff_exists_isLocS_rows
-- name    : GlobalTheory.RowSphOff.exists_isLocS_rows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T09:51:43.099792+00:00
-- url     : https://prove2.me/theorems/6ea97ad2-7657-5392-9961-5952470172d8
-- title:
--   Row Sph Off: exists is Loc S rows
-- statement:
--   The Row Sph Off construction uses the exists is Loc S rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalAwayFromTypes.lean#L208-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalAwayFromTypes.lean#L208-L238

import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_54.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsLocS
import Definitions.hex_a8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameSplitPlaceEntriesOffPlace
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedNeBotOfFixedVectorConj
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedNeBotOfFixedVector
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorIdentityIsotypicConjugateType
import Definitions.hex_4e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePlacesMemPlacesOverGenerators
import Definitions.hex_3a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameComponentEqOneOffSplitPlaceOfTrivOutsideStatement
import Definitions.hex_b4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceOverSplitPlaceEqChosenOrConjugateStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteTypeSpannedBySplitPlaceLocalComponentStatement
import Definitions.hex_d4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardFrameSplitConjMemIntegralMatricesStatement
import Definitions.hex_7a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualFrameConjugatePlaceIntegralStatement
import Definitions.hex_06.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralGLPullbackContinuousRingEquivStatement
import Definitions.hex_69.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalAwayFromTypes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2
open scoped TensorProduct
open Formalism.IndefR.principalLevelFrame Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.RowSphOff

theorem GlobalTheory.RowSphOff.exists_isLocS_rows (hH : GlobalTheory.Published.HarishChandraFinite) (hC : GlobalTheory.Published.CuspRapidDecay) (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (hP : Pins R F cG) (σ : D.what₂.FT) (s : SplitPlace D.host.E) : ∃ τ, GlobalTheory.HeightCounting.IsLocS (principalLevelFrame.rowRepR R.θ (Y.eFT σ)).S s τ := by sorry
