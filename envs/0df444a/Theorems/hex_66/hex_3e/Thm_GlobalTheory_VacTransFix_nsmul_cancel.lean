-- Prove2me | Theorems.hex_66.hex_3e.Thm_GlobalTheory_VacTransFix_nsmul_cancel
-- name    : GlobalTheory.VacTransFix.nsmul_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:33:54.519483+00:00
-- url     : https://prove2.me/theorems/663e8ff4-74f9-5947-8a2e-44cb56018d31
-- title:
--   Vac Trans Fix: nsmul cancel
-- statement:
--   The Vac Trans Fix construction uses the nsmul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenSubgroupFixVacuumTranslates.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenSubgroupFixVacuumTranslates.lean#L33-L41

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRatConstMul
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_90.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfIsVacO
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasInfExpMulOfIsOpenKer
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatAtTrivAtOfSplit
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanInverseThetaIdentity
import Definitions.hex_50.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenSubgroupPreservesLattice
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlacePairMovesLatticeVacuumReading
import Definitions.hex_62.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalPointsFinitePartSelfDualLatticeIff
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_bc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenSubgroupFixVacuumTranslates
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_AdLat_Tower_nsmul_cancel
import Theorems.hex_9b.hex_1c.Thm_GlobalTheory_AdLat_Translate_nsmul_cancel
import Theorems.hex_34.hex_6b.Thm_GlobalTheory_Dict_UWLat_nsmul_cancel
import Theorems.hex_6b.hex_a2.Thm_GlobalTheory_Ker_TorusMean_nsmul_cancel
import Theorems.hex_eb.hex_b0.Thm_GlobalTheory_Ker_ZakEx_nsmul_cancel
import Theorems.hex_84.hex_a2.Thm_GlobalTheory_MarkCoset_nsmul_cancel
import Theorems.hex_79.hex_49.Thm_GlobalTheory_MarkUniq_nsmul_cancel
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_MatchParts_nsmul_cancel
import Theorems.hex_28.hex_1a.Thm_GlobalTheory_SW_HaarLevel_nsmul_cancel
import Theorems.hex_77.hex_6f.Thm_GlobalTheory_TateTower_nsmul_cancel
import Theorems.hex_54.hex_df.Thm_PI_WAU_B_nsmul_cancel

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
open GlobalTheory GlobalTheory.VacTransFix

theorem GlobalTheory.VacTransFix.nsmul_cancel {D : D7} {V W : HSp D} {M : ℕ} (hM : M ≠ 0) {x x' : WO V W} (h : M • x = M • x') : x = x' := by sorry
