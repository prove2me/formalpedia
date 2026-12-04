-- Prove2me | Theorems.hex_73.hex_3d.Thm_P2M_GlobalTheory_MemLoc_CrisRegular__B_tB_8f3cfe9e18e3
-- name    : P2M_GlobalTheory_MemLoc_CrisRegular__B_tB_8f3cfe9e18e3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:56.817616+00:00
-- url     : https://prove2.me/theorems/733df33f-73fa-5308-bc2a-736ae8ff94a3
-- title:
--   P2 M Global Theory Mem Loc Cris Regular  B t B 8f3cfe9e18e3: P2 M Global Theory Mem Loc Cris Regular  B t B 8f3cfe9e18e3
-- statement:
--   The P2 M Global Theory Mem Loc Cris Regular  B t B 8f3cfe9e18e3 construction uses the P2 M Global Theory Mem Loc Cris Regular  B t B 8f3cfe9e18e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularOfTensorInj.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularOfTensorInj.lean#L53-L55

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariant
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_b8.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramifiedStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvectorStatement
import Definitions.hex_73.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCharacterOfGaloisStableLineCLTateStatement
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfFullGaloisLineUnitsStatement
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisExistsTPowMulThetaNeZeroStatement
import Definitions.hex_18.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnitStatement
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfInertiaFrobeniusStatement
import Definitions.hex_52.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfFrobeniusUnitEigenvectorGaloisLineStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.CrisRegular
variable {l : ℕ} [Fact l.Prime] (C : Core l)

theorem P2M_GlobalTheory_MemLoc_CrisRegular__B_tB_8f3cfe9e18e3 (g : GQ l) : Per.σB g C.tB = C.qB ((C.χ g : ℤ_[l]) : ℚ_[l]) * C.tB := by sorry

alias «GlobalTheory».«MemLoc».«CrisRegular».«σB_tB» := P2M_GlobalTheory_MemLoc_CrisRegular__B_tB_8f3cfe9e18e3
