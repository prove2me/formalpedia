-- Prove2me | Theorems.hex_af.hex_6b.Thm_GlobalTheory_HermitianSkewAdaptation_plane_skew
-- name    : GlobalTheory.HermitianSkewAdaptation.plane_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:23:07.375163+00:00
-- url     : https://prove2.me/theorems/af6b6e6a-500e-5c9f-94d4-b87ae6a64239
-- title:
--   Hermitian Skew Adaptation: plane skew
-- statement:
--   The Hermitian Skew Adaptation construction uses the plane skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageSuccessorCoefficients.lean#L304-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerStageSuccessorCoefficients.lean#L304-L313

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_PlaneSkew_plane_skew
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
open GlobalTheory.SqStepK GlobalTheory.SqStepBig
variable {D : D7}

theorem GlobalTheory.HermitianSkewAdaptation.plane_skew {B : Base D.host.F D.host.E} (hB : B.IsGood D.sp.cm.sig) {S S₁ : HSp D} {Λ Λ₁ ι x y}
    (hs : PlaneSplit S S₁ Λ Λ₁ ι x y) {n n₁ : ℕ} {Y : Spc D.host.F D.host.E n}
    {Y₁ : Spc D.host.F D.host.E n₁} (o : OverW S Λ Y) (o₁ : OverW S₁ Λ₁ Y₁) {r s r₁ s₁ : ℕ}
    (hY : Y.IsSkew D.sp.cm.sig B r s) (hY₁ : Y₁.IsSkew D.sp.cm.sig B r₁ s₁) {i₀ i₁ : ℕ} (h01 : i₀ < i₁) (h1n : i₁ < n) :
    ∃ Y' H, (reS Y Y').IsSkew D.sp.cm.sig B r s ∧ Plane.IsAdapted D.sp.cm.sig B H (reS Y Y') Y₁ i₀ i₁ := by sorry
